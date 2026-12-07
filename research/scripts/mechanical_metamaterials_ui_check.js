"use strict";
// Exercise the actual embedded UI script with a minimal document/event double.
// This is a wiring/refusal/markup replay, NOT a browser rendering test.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const vm = require("node:vm");
const path = require("node:path");
const html = fs.readFileSync(path.resolve(__dirname,"../../lab/mechanical-metamaterials.html"),"utf8");
const scripts = [...html.matchAll(/<script\b[^>]*>([\s\S]*?)<\/script>/g)].map(m=>m[1]);
assert.equal(scripts.length,2);
const els = new Map(), downloads=[], urls=new Map();
class Element {
  constructor(id="") {
    this.id=id; this._html=""; this.children=[];this.listeners={};
    this.value="";this.checked=false;this.disabled=false;this.dataset={};
    this.textContent="";this.classList={toggle(){}};
  }
  set innerHTML(v){
    this._html=v;
    this.children=[...v.matchAll(/<button\b[^>]*data-n="(\d+)"[^>]*>/g)].map(m=>{const e=new Element();e.dataset.n=m[1];return e;});
  }
  get innerHTML(){return this._html;}
  querySelectorAll(selector){assert.equal(selector,"button");return this.children;}
  addEventListener(type,fn){(this.listeners[type]??=[]).push(fn);}
  dispatch(type){for (const fn of this.listeners[type]??[])fn({target:this});}
  click(){if(this.href){downloads.push({name:this.download,blob:urls.get(this.href)});return;}if(!this.disabled)this.dispatch("click");}
  remove(){}
  append(){}
}
for (const match of html.matchAll(/\bid="([^"]+)"/g)) {
  if(!els.has(match[1]))els.set(match[1],new Element(match[1]));
}
const find=id=>{assert(els.has(id),"unknown element: "+id);return els.get(id);};
const initial={radius:"75","ratio-mode":"third",ratio:"33",direction:"radial",beta:"900",hand:"ccw",policy:"auto",view:"crease",paper:"A4"};
for(const [id,value] of Object.entries(initial))find(id).value=value;
let printed=0;
const context=vm.createContext({
  document:{getElementById:find,createElement:()=>new Element(),body:new Element()},
  window:{print(){printed++;}},
  URL:{createObjectURL(blob){const u="blob:"+urls.size;urls.set(u,blob);return u;},revokeObjectURL(){}},
  Blob,setTimeout:()=>0,console
});
scripts.forEach(s=>vm.runInContext(s,context));
const htmlOf=id=>find(id).innerHTML;
const input=(id,value,type="change")=>{find(id).value=String(value);find(id).dispatch(type);};
const click=id=>find(id).click();
assert.equal(find("sweep").children.length,4);
for(const w of ["19.546","16.070","12.500","5.198"])assert(htmlOf("sweep").includes(w+" mm"));
assert.equal(find("focus-title").textContent,"7-sided specimen");
find("sweep").children[3].click();
assert.equal(find("focus-title").textContent,"30-sided specimen");
input("view","projection");assert(find("focus-caption").textContent.includes("no global layer assignment"));
input("view","vertex");assert.equal([...htmlOf("focus-drawing").matchAll(/<line /g)].length,4);
click("reset");
input("ratio-mode","custom");input("ratio",0,"input");
assert(find("print-all").disabled&&find("print-active").disabled&&find("svg-export").disabled);
assert(htmlOf("local-result").includes("Existence: yes"));
input("ratio",50,"input");assert(!find("print-all").disabled);
input("direction","custom");input("beta",0,"input");
assert(find("print-all").disabled&&htmlOf("local-result").includes("outside domain"));
input("beta",1800,"input");assert(find("print-all").disabled);
input("beta",1600,"input");input("policy","C");
assert(find("print-active").disabled&&htmlOf("local-result").includes("Existence: yes"));
find("sweep").children[2].click();assert(!find("print-active").disabled);
click("reset");input("radius",85,"input");
assert.equal(find("radius-out").textContent,"85 mm");
input("paper","Letter");click("print-all");
assert.equal(printed,1);assert.equal([...htmlOf("print-root").matchAll(/class="print-page"/g)].length,4);
assert.equal([...htmlOf("print-root").matchAll(/width="173\.000000mm"/g)].length,4);
assert.equal([...htmlOf("print-root").matchAll(/aria-label="Horizontal 50 mm ruler"/g)].length,4);
assert.equal([...htmlOf("print-root").matchAll(/aria-label="Vertical 50 mm ruler"/g)].length,4);
assert(find("page-size").textContent.includes("letter"));
click("print-coupons");assert.equal(printed,2);
assert.equal([...htmlOf("print-root").matchAll(/class="coupon-pair"/g)].length,4);
assert.equal([...htmlOf("print-root").matchAll(/width="60mm" height="60mm"/g)].length,8);
for(const id of ["svg-export","json-export","csv-export","log-export"])click(id);
assert.equal(downloads.length,4);
(async()=>{
  const [svg,json,csv,log]=await Promise.all(downloads.map(x=>x.blob.text()));
  assert(svg.includes('width="173.000000mm"')&&svg.includes("exploratory worksheet"));
  const data=JSON.parse(json);assert.equal(data.cases.length,4);assert.deepEqual(data.cases[0].r,[1,3]);
  assert.equal(data.shared.R,85);
  assert.equal(csv.trim().split(/\r?\n/).length,97);
  assert.equal(log.trim().split(/\r?\n/).length,1);
  assert.equal([...htmlOf("boundary-controls").matchAll(/class="tag ok"/g)].length,7);
  console.log("PASS UI wiring replay: controls, 3 views, degenerate/selected witness refusals, print markup and 4 export payloads (document double; not a browser layout test)");
})().catch(e=>{console.error(e);process.exitCode=1;});
