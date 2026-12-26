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
Local Notation low k := (lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation contact := lin3x05_guard.contact.
(* lin3xt2_root (part law, MISSING ROOT at an EVEN date, off the line): regular and child frame, C = 0 or 2 mod 4, ANY contact AP < x < toll.
   The visit is the plain lean (the slot gap is large: the normal gap at 0 mod 4, the middle fee at 2 mod 4), drop scale K = fall.
   Conclusion: the root row is left with the lean rear behind the marker C/2, read from date S C on (marker S C / 2 = C/2: at an even date the marker does not move). *)
Definition missE k : Prop := (AP (upperP k)<contact k<tollL (upperP k))%Z.
Definition leanBottomE k U : list run :=
 let P:=upperP k in let C:=rootDate k in let '(_,G,a,b):=slots k C in
 trailRuns [sixGap P] (lin3xt2_walk.leanRearG P (contact k) G (fall (low k) (contact k)) a b (secondOut k C U)).
Definition rootAtE n (B:list run) dst :=
 let k:=level n in let C:=S (rootDate k) in let d:=low k in let r:=seed k in
 exists R w,onRoot n R C w dst /\ kept d r C (C/2) R w B.
Lemma even_half C : C mod 2=0 -> markerAt 2 C=C/2 /\ S C/2=C/2.
Proof.
 intro E. unfold markerAt. rewrite Nat.add_1_r.
 assert (S C/2=C/2);[|split;assumption].
 pose proof (Nat.div_mod C 2 ltac:(discriminate)) as D. rewrite E in D.
 symmetry. apply (Nat.div_unique (S C) 2 (C/2) 1);[lia|]. lia.
Qed.
Lemma even_four C : C mod 2=0 -> C mod 4=0 \/ C mod 4=2.
Proof.
 intro O. pose proof (Nat.div_mod C 4 ltac:(lia)) as A. pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)) as B. lia.
Qed.
Lemma slots_none k C : 12<=C -> C mod 2=0 -> exists m G b,slots k C=(m,G,None,b).
Proof.
 intros L E. destruct (even_four C E) as [M|M].
 - do 3 eexists. exact (lin3i20_kinds.slots_zero k C L M).
 - do 3 eexists. exact (lin3i09_slots.slots_two k C L M).
Qed.
(* the stock of a slot with no fee gives a big slot gap (lin3e766_turn.spare_room, from the stock alone) *)
Lemma stock_room d r rs G b : viable d r -> stocked (dP d) (dM d) [lvOf (dP d) (rs,G,None,b)] ->
 (4096<=G)%N /\ (KR (dP d)+tollL (dP d)+4<=Z.of_N G)%Z.
Proof.
 intros V Stock. unfold stocked in Stock. rewrite lin3e551_read.visible_row in Stock. cbn [pocket lin3e34_tr.GI] in Stock.
 assert (K:1<=dP d) by (pose proof (proj1 (proj1 (proj2 V)));lia).
 pose proof (KR_UKg _ K). pose proof (AP_UKg _ K).
 pose proof (proj1 (two_landings _ (proj1 (proj2 V)))).
 assert (U:UKg (dP d)=tollL (dP d)) by exact (UKg_C _).
 pose proof (UKg_C (dP d)) as Un. destruct b;unfold lin3e34_tr.B0of in *;lia.
Qed.
Theorem root_leanE n U c : let k:=level n in
 7<=k -> rootDate k mod 2=0 -> missE k -> atRoot n U c -> exists dst,c -[tm]->+ dst /\ rootAtE n (leanBottomE k U) dst.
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
 exists dst. split;[exact Run|]. unfold rootAtE. fold k C d r. rewrite E2.
 eexists. eexists. split;[exact End|]. split;[exact Next|].
 unfold leanBottomE. fold C. rewrite S2. change (upperP k) with P. rewrite Ex,E1,<-Out. unfold afterLean,fall. cbn [runsZ runsA runsB]. fold d P. rewrite lin3e323_base.split_trail. reflexivity.
Qed.
