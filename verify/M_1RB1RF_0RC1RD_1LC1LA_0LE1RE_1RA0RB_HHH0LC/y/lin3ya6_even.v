(* lin3ya6_even (stage lin3ya6): THE MISSING ROOT AT AN EVEN DATE OVER ANY ROWS.  lin3xt2_root.root_leanE fixes the rows under the root to an ordinary row two; the proof never uses it.  Here B is a variable, row two at 0 mod 4 included. *)
From L3 Require lin3xi2_seed lin3xt2_site lin3xt2_even lin3xs4_stop lin3xt2_root.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper.
From L3 Require Import lin3e573_order lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root.
From L3 Require lin3e504_hist lin3e504_class lin3e91_chain lin3e318_three lin3e323_land lin3e323_base lin3e530_ledger lin3e544_head lin3e548_cut lin3e594_pass lin3e664_solid lin3e665_align lin3e672_budget lin3e675_drop lin3e679_cfz lin3e695_base lin3e695_drop lin3e717_cap lin3e720_law lin3i24_root lin3x05_guard lin3x05_one lin3x05_slot lin3xe3_num lin3xe3_walk lin3xe3_root lin3exi_walk lin3v10_slot lin3e664_prefix lin3e695_edge lin3e669_align lin3e669_origin lin3e558_quiet lin3i20_kinds lin3i09_slots lin3xt2_walk lin3e504_class.
From L3 Require Import lin3e664_prefix lin3e558_quiet lin3e108_end lin3e672_budget lin3e659_bound lin3e716_rear lin3e669_origin lin3e551_read.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt passGaps upperP slots tollL AP KR lin3xt2_walk.leanRearG secondOut lin3e540_touch.atDate.
From L3 Require Import lin3xt2_root.
Local Notation low k := (lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation contact := lin3x05_guard.contact.
Theorem even_left n B c : let k:=level n in
 7<=k -> rootDate k mod 2=0 -> missE k -> lin3xi2_seed.atRootB n B c -> exists dst,c -[tm]->+ dst /\ lin3xt2_site.leftAt n (lin3xt2_even.leanB k B) dst.
Proof.
 intros k K Ev Pr (Arr & Rear & _). set (C:=rootDate k) in *. pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 set (d:=low k) in *. set (r:=seed k) in *. set (m:=markerAt 2 C) in *. set (P:=dP d).
 destruct (landed_fields n C c _ K F Arr Rear) as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 destruct (slots_none k C L12 Ev) as (m1 & G1 & b1 & S1). pose proof S1 as S2. rewrite S1 in Vis. injection Vis as EM EG Ea Eb. subst G1 a b1.
 destruct (bottom_ready k K) as [V Rap]. fold d r in V,Rap.
 destruct Fields as (_ & Stock & _). fold d r m in Stock.
 destruct (stock_room d r _ G b V Stock) as [Min Room].
 destruct (even_half C Ev) as [E1 E2]. fold m in E1.
 assert (Ex:contact k=valueAt d r C m) by reflexivity.
 pose proof (lin3xe3_root.big_up k K) as Big. change (upperP k) with P in Big,Pr,At. unfold missE in Pr. change (upperP k) with P in Pr. rewrite Ex in Pr.
 set (h:=C/2) in *. rewrite E1 in Pr,I,At.
 pose proof (bottom_age k C K F) as Age.
 assert (UH:h<=C) by (unfold h;pose proof (Nat.Div0.mul_div_le C 2);lia).
 destruct (lin3e664_prefix.usable d r C V) as (Mw & Next & Bounds).
 assert (Eq:wideMarker d r C=h).
 { destruct (lt_dec (wideMarker d r C) h) as [J|J];[|unfold h in *;lia].
   pose proof (proj1 (lin3e695_edge.first_iff d r C V Rap) (or_introl J)) as W.
   change (tollL P<=valueAt d r C h)%Z in W. lia. }
 rewrite Eq in Next,Bounds.
 assert (Paid:lin3e594_pass.paidSteps d r C h).
 { intros i J. split.
   - exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (proj1 (Bounds i J))).
   - refine (lin3e669_align.bottom_land k C C i K F (le_n _) _ (Bounds i J)). unfold markerAt,h in *. pose proof (Nat.Div0.div_le_mono C (C+1) 2 ltac:(lia)). lia. }
 assert (Res:(valueAt d r C h mod lin3e9_inv.mZ (dh d)=dc d)%Z).
 { pose proof (Nat.Div0.mul_div_le C 2) as HD. unfold d,r. rewrite bottom_price by lia. exact (proj2 (lin3e504_class.marker_class k (S C) h ltac:(lia) ltac:(unfold h;lia)) ltac:(unfold h;lia)). }
 pose proof (proj2 (lin3e695_drop.aligned_drop d _ (lin3e695_base.root_lined k K) Res Pr)) as Dr.
 pose proof (lin3xt2_walk.slot_leanG d r C h _ G None b T V Min ltac:(revert Room;unfold P;clear;intro;lia) UH I Paid Pr Dr) as Up.
 fold P in Up. pose proof (root_cash k C ltac:(lia)) as Cash. fold d r in Cash. rewrite Cash in Up.
 destruct (free_walk n (lin3e91_chain.Fb1R (S n)) T C _ c _ _ (root_room' n C K F) At Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xt2_site.leftAt. fold k C d r m. rewrite E1.
 eexists. eexists. split;[exact End|]. split;[exact Next|].
 unfold lin3xt2_even.leanB. cbv zeta. fold C. rewrite S2. change (upperP k) with P. rewrite Ex,E1,<-Out. unfold afterLean,fall. cbn [runsZ runsA runsB]. fold d P. rewrite lin3e323_base.split_trail. reflexivity.
Qed.
Theorem even_law n B c : let k:=level n in 7<=k -> rootDate k mod 2=0 -> missE k -> lin3xi2_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (lin3xt2_site.leanRearR k (lin3xt2_even.leanB k B)) dst.
Proof.
 intros k K Ev Pr At. destruct (even_left n B c K Ev Pr At) as (mid & R1 & L). destruct (lin3xt2_site.left_site n _ mid K L) as (dst & R2 & S2).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|exact S2].
Qed.
