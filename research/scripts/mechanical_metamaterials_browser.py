#!/usr/bin/env python3
"""Optional actual browser replay (requires Python playwright + Chromium).
No network or hosting. Pass --pdf-output to also make the default Letter set.
"""
from __future__ import annotations

import argparse
import csv
import io
import json
from pathlib import Path
import tempfile

from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[2]
LAB = ROOT / "lab/mechanical-metamaterials.html"


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--pdf-output",type=Path)
    parser.add_argument("--screenshots",type=Path)
    parser.add_argument("--chromium-executable",help="Explicit alternate local Chromium binary")
    args=parser.parse_args()
    if args.screenshots:
        args.screenshots.mkdir(parents=True,exist_ok=True)
    with sync_playwright() as p, tempfile.TemporaryDirectory() as temp:
        browser=p.chromium.launch(executable_path=args.chromium_executable)
        context=browser.new_context(viewport={"width":1440,"height":1000},accept_downloads=True)
        page=context.new_page()
        errors=[]; external=[]
        page.on("pageerror",lambda e:errors.append(str(e)))
        page.on("request",lambda r:external.append(r.url) if r.url.startswith(("http:","https:")) else None)
        page.goto(LAB.as_uri(),wait_until="load")
        page.locator("#sweep .motif").nth(3).wait_for()
        assert page.locator("#sweep .motif").count()==4
        assert [page.locator("#sweep .metric").nth(i).inner_text() for i in range(4)]==["19.546 mm","16.070 mm","12.500 mm","5.198 mm"]
        assert page.locator("#order-table tbody tr").count()==4
        if args.screenshots: page.screenshot(path=str(args.screenshots/"desktop.png"),full_page=True)
        page.get_by_role("button",name="Select 30 sides").click()
        assert page.locator("#focus-title").inner_text()=="30-sided specimen"
        page.locator("#view").select_option("projection")
        assert "no global layer assignment" in page.locator("#focus-caption").inner_text()
        assert page.locator("#focus-drawing svg").count()==1
        if args.screenshots: page.screenshot(path=str(args.screenshots/"projection.png"),full_page=True)
        page.locator("#view").select_option("vertex")
        assert page.locator("#focus-drawing svg line").count()==4
        page.locator("#view").select_option("crease")
        # Mirror must change only planar coordinate reflection, preserving line styles and sizes.
        before=page.locator("#focus-drawing svg line").evaluate_all("(els)=>els.map(e=>[+e.getAttribute('x1'),+e.getAttribute('y1'),+e.getAttribute('x2'),+e.getAttribute('y2'),e.getAttribute('class')])")
        page.locator("#hand").select_option("cw")
        after=page.locator("#focus-drawing svg line").evaluate_all("(els)=>els.map(e=>[+e.getAttribute('x1'),+e.getAttribute('y1'),+e.getAttribute('x2'),+e.getAttribute('y2'),e.getAttribute('class')])")
        assert len(before)==len(after)==90
        for (x1,y1,x2,y2,cl),(u1,v1,u2,v2,cl0) in zip(before,after):
            assert max(abs(x1+u1),abs(x2+u2),abs(y1-v1),abs(y2-v2))<1e-6 and cl==cl0
        page.locator("#reverse").check()
        flipped=page.locator("#focus-drawing svg line").evaluate_all("(els)=>els.map(e=>e.getAttribute('class'))")
        assert all((x[4],y) in (("crease m","crease v"),("crease v","crease m")) for x,y in zip(after,flipped))
        page.locator("#reset").click()
        page.locator("#ratio-mode").select_option("custom")
        page.locator("#ratio").press("Home")
        assert page.locator("#print-all").is_disabled()
        assert page.locator("#print-active").is_disabled()
        assert page.locator("#svg-export").is_disabled()
        assert "Existence: yes" in page.locator("#local-result").inner_text()
        page.locator("#ratio").evaluate("(el)=>{el.value='50';el.dispatchEvent(new Event('input',{bubbles:true}));}")
        assert not page.locator("#print-all").is_disabled()
        page.locator("#direction").select_option("custom")
        page.locator("#beta").press("Home")
        assert page.locator("#print-all").is_disabled()
        assert "outside domain" in page.locator("#local-result").inner_text()
        page.locator("#beta").press("End")
        assert page.locator("#print-all").is_disabled()
        page.locator("#beta").evaluate("(el)=>{el.value='1600';el.dispatchEvent(new Event('input',{bubbles:true}));}")
        page.locator("#policy").select_option("C")
        assert page.locator("#print-active").is_disabled()
        assert "Existence: yes" in page.locator("#local-result").inner_text()
        page.get_by_role("button",name="Select 12 sides").click()
        assert not page.locator("#print-active").is_disabled()
        page.locator("#reset").click()
        page.locator("#radius").press("End")
        assert page.locator("#radius-out").inner_text()=="85 mm"
        # Verify browser downloads, contents, exact rational parameters.
        def download(selector):
            with page.expect_download() as d:
                page.locator(selector).click()
            result=d.value
            target=Path(temp)/result.suggested_filename
            result.save_as(target)
            return target.read_text()
        svg=download("#svg-export")
        assert 'width="173.000000mm"' in svg and 'class="crease' in svg and "exploratory worksheet" in svg
        records=json.loads(download("#json-export"))
        assert records["shared"]["R"]==85 and len(records["cases"])==4
        assert records["cases"][0]["r"]==[1,3]
        assert all(c["gluing"]["check"]["ok"] for c in records["cases"])
        rows=list(csv.DictReader(io.StringIO(download("#csv-export"))))
        assert len(rows)==96 and {r["R_mm"] for r in rows}=={"85"}
        assert len(list(csv.reader(io.StringIO(download("#log-export")))))==1
        print("PASS browser: controls, selection, three views, mirror, M/V reversal, refusals, and four real file downloads")
        # Intercept only print dialog; still use Chromium print rendering and PDF vector verification.
        page.evaluate("window.print=()=>{document.documentElement.dataset.printCalled='yes';}")
        for size in ("A4","Letter"):
            page.locator("#paper").select_option(size)
            page.locator("#print-all").click()
            assert page.locator("#print-root .print-page").count()==4
            assert page.locator("#print-root [aria-label='Horizontal 50 mm ruler']").count()==4
            assert page.locator("#print-root [aria-label='Vertical 50 mm ruler']").count()==4
            pdf=page.pdf(prefer_css_page_size=True,print_background=True)
            pdf_check(pdf,4,size,expected_print_pattern_width=170)
            if args.screenshots:
                (args.screenshots/("max-"+size+".pdf")).write_bytes(pdf)
            page.locator("#print-coupons").click()
            assert page.locator("#print-root .print-page").count()==4
            assert page.locator("#print-root .coupon-pair circle.cut").count()==8
            pdf=page.pdf(prefer_css_page_size=True,print_background=True)
            pdf_check(pdf,4,size,expected_coupons=True)
        print("PASS Chromium print rendering: A4 and US Letter, max radius 85 mm, 4 pages each; both 50 mm calibration bars and 170 mm cut diameter scale checked")
        # Deliverable: 4 default uncut worksheets + 4 matched local pair pages, Letter.
        if args.pdf_output:
            from pypdf import PdfReader,PdfWriter
            page.locator("#reset").click();page.locator("#paper").select_option("Letter")
            page.locator("#print-all").click()
            a=page.pdf(prefer_css_page_size=True,print_background=True)
            pdf_check(a,4,"Letter",expected_print_pattern_width=150)
            page.locator("#print-coupons").click()
            b=page.pdf(prefer_css_page_size=True,print_background=True)
            pdf_check(b,4,"Letter",expected_coupons=True)
            writer=PdfWriter()
            for buf in (a,b):
                for pg in PdfReader(io.BytesIO(buf)).pages: writer.add_page(pg)
            writer.add_metadata({"/Title":"Fujimoto paper-motif reference worksheets and isolated vertex coupons","/Subject":"Nonstructural paper research; actual size/100%; no global fold certificate"})
            args.pdf_output.parent.mkdir(parents=True,exist_ok=True)
            with args.pdf_output.open("wb") as f: writer.write(f)
            print(f"WROTE {args.pdf_output} (8 Letter pages)")
        page.locator("#reset").click()
        page.set_viewport_size({"width":320,"height":780})
        assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")
        if args.screenshots:page.screenshot(path=str(args.screenshots/"mobile.png"),full_page=True)
        page.get_by_role("button",name="Select 9 sides").click()
        assert page.locator("#focus-title").inner_text()=="9-sided specimen"
        assert not errors,errors
        assert not external,external
        print("PASS 320 px layout, native controls, zero uncaught page errors, zero external requests")
        context.close();browser.close()


def pdf_check(data,pages,size,*,expected_print_pattern_width=None,expected_coupons=False):
    """Inspect actual output vector endpoints; no assumption about print dialogue."""
    import fitz
    doc=fitz.open(stream=data,filetype="pdf")
    assert len(doc)==pages,(size,len(doc))
    pt=72/25.4
    w,h=(210,297) if size=="A4" else (215.9,279.4)
    for page in doc:
        assert abs(page.rect.width-w*pt)<1 and abs(page.rect.height-h*pt)<1
        text=page.get_text()
        assert "50 mm horizontal" in text and "50 mm vertical" in text and "Source " in text
        # Chromium's vector calibration paths consist of separate line segments.
        horizontal=vertical=False
        cut_shapes=[]
        for path in page.get_drawings():
            for op in path["items"]:
                if op[0]=="l":
                    a,b=op[1:]
                    dx,dy=abs(a.x-b.x),abs(a.y-b.y)
                    horizontal|=abs(dx-50*pt)<.6 and dy<.05
                    vertical|=abs(dy-50*pt)<.6 and dx<.05
            rect=path["rect"]
            # Cut outlines are stroked; with print_background Chromium also emits the
            # page's white background as a large filled path, which is not a cut shape.
            if path.get("color") is not None and rect.width>30*pt and rect.height>30*pt:
                cut_shapes.append(rect)
        assert horizontal and vertical,(size,horizontal,vertical)
        if expected_print_pattern_width:
            # B0 is at the top. Regular n-gon coordinate bounds can be a little less
            # than the circumdiameter; the radial-cut polygon has the largest box.
            want=expected_print_pattern_width*pt
            widest=max(max(r.width,r.height) for r in cut_shapes)
            assert .95*want<=widest<=want+1,(size,widest,want)
        if expected_coupons:
            discs=[r for r in cut_shapes if abs(r.width-56*pt)<.8 and abs(r.height-56*pt)<.8]
            assert len(discs)>=2,(size,len(discs))
        assert "Exploratory" in text or "Cut disks" in text
    doc.close()


if __name__=="__main__":
    main()
