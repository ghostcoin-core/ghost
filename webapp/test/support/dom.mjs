import assert from "node:assert/strict";

// The markup of the element with `id`, its closing tag included.
export function elementMarkup(html, id) {
  const open = new RegExp(`<([a-z]+)\\b[^>]*\\bid="${id}"[^>]*>`, "i").exec(html);
  assert.ok(open, `index.html has an element with id ${id}`);
  const re = new RegExp(`<(/?)${open[1]}\\b[^>]*>`, "gi");
  re.lastIndex = open.index;
  let depth = 0;
  for (let m = re.exec(html); m; m = re.exec(html)) {
    depth += m[1] ? -1 : 1;
    if (depth === 0) return html.slice(open.index, m.index + m[0].length);
  }
  assert.fail(`the element with id ${id} is closed`);
}

export function elementClass({ title = false, eventExtras = false } = {}) {
  return class Element {
    constructor(tag, id = null) {
      this.tagName = tag;
      this.id = id;
      this.children = [];
      this.text = "";
      if (title) this.title = "";
      this.dataset = {};
      this.attributes = {};
      this.listeners = {};
      this.hidden = false;
      this.value = "";
      this.disabled = false;
      const classes = new Set();
      this.classList = {
        add: (c) => classes.add(c),
        remove: (c) => classes.delete(c),
        contains: (c) => classes.has(c),
        toggle: (c, on = !classes.has(c)) => (on ? classes.add(c) : classes.delete(c), on),
      };
    }
    get textContent() {
      return this.text + this.children.map((c) => c.textContent).join("");
    }
    set textContent(value) {
      this.children = [];
      this.text = String(value);
    }
    get childElementCount() {
      return this.children.length;
    }
    get parentElement() {
      return (this.parent ??= new Element("div"));
    }
    replaceChildren(...children) {
      this.text = "";
      this.children = children;
    }
    append(...children) {
      this.children.push(...children);
    }
    appendChild(child) {
      this.children.push(child);
      return child;
    }
    setAttribute(name, value) {
      this.attributes[name] = String(value);
    }
    getAttribute(name) {
      return this.attributes[name] ?? null;
    }
    toggleAttribute(name, on) {
      if (on) this.attributes[name] = "";
      else delete this.attributes[name];
    }
    querySelectorAll(tag) {
      return this.children.flatMap((c) => [...(c.tagName === tag ? [c] : []), ...c.querySelectorAll(tag)]);
    }
    addEventListener(type, handler) {
      (this.listeners[type] ??= []).push(handler);
    }
    focus() {}
    fire(type, extra = {}) {
      for (const handler of this.listeners[type] ?? []) handler({ preventDefault() {}, key: undefined, ...(eventExtras ? extra : {}) });
    }
  };
}

export function createDocument(Element, tags, { parseDisabled = false } = {}) {
  const elements = new Map();
  const document = {
    getElementById(id) {
      if (!tags.has(id)) return null;
      if (!elements.has(id)) {
        const el = new Element("x", id);
        el.hidden = /\shidden[\s>]/.test(tags.get(id));
        if (parseDisabled) el.disabled = /\sdisabled[\s>]/.test(tags.get(id));
        for (const m of tags.get(id).matchAll(/\sdata-([a-z]+)="([^"]*)"/g)) el.dataset[m[1]] = m[2];
        elements.set(id, el);
      }
      return elements.get(id);
    },
    createElement: (tag) => new Element(tag),
    querySelectorAll: () => [],
    addEventListener() {},
  };
  return { document, elements };
}
