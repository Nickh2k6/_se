// Screenshot switcher: turn every [data-gallery-panel] into a tab; with no JS, all screenshots stay stacked
for (const gallery of document.querySelectorAll('[data-gallery]')) setupGallery(gallery);

function setupGallery(gallery) {
  const tablist = gallery.querySelector('[data-gallery-tabs]');
  const panels = [...gallery.querySelectorAll('[data-gallery-panel]')];
  const id = gallery.id || `gallery-${Math.random().toString(36).slice(2, 7)}`;

  // ---------- one tab button per panel ----------
  const tabs = panels.map((panel, i) => {
    const tab = document.createElement('button');
    tab.type = 'button';
    tab.className = 'term__pick';
    tab.textContent = panel.dataset.galleryPanel;
    tab.id = `${id}-tab-${i}`;
    tab.setAttribute('role', 'tab');
    panel.id = `${id}-panel-${i}`;
    panel.setAttribute('role', 'tabpanel');
    panel.setAttribute('aria-labelledby', tab.id);
    tab.setAttribute('aria-controls', panel.id);
    tab.addEventListener('click', () => select(i));
    tablist.append(tab);
    return tab;
  });
  tablist.hidden = false;
  gallery.classList.add('is-tabbed');

  // ---------- switch: only the chosen panel shows; the others are hidden ----------
  function select(index, focus = false) {
    tabs.forEach((tab, i) => {
      const on = i === index;
      tab.setAttribute('aria-selected', String(on));
      tab.setAttribute('aria-pressed', String(on));
      tab.tabIndex = on ? 0 : -1;
      panels[i].hidden = !on;
    });
    if (focus) tabs[index].focus();
  }

  // Left/right arrows move between tabs (the usual keyboard pattern for tabs)
  tablist.addEventListener('keydown', (event) => {
    const current = tabs.indexOf(document.activeElement);
    if (current < 0) return;
    const step = { ArrowRight: 1, ArrowLeft: -1 }[event.key];
    if (event.key === 'Home') { event.preventDefault(); select(0, true); }
    else if (event.key === 'End') { event.preventDefault(); select(tabs.length - 1, true); }
    else if (step) { event.preventDefault(); select((current + step + tabs.length) % tabs.length, true); }
  });

  select(0);
}
