(* lin3xe3_root: the child's MISSING root contact at a root date C = 3 mod 4 (AP < x < toll), LEAN2 band.  Twin of lin3x05_three.occupied_three. *)
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper.
From L3 Require Import lin3e573_order lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root.
From L3 Require lin3e504_hist lin3e504_class lin3e91_chain lin3e318_three lin3e323_land lin3e323_base lin3e530_ledger lin3e544_head lin3e548_cut lin3e594_pass lin3e664_solid lin3e665_align lin3e672_budget lin3e675_drop lin3e679_cfz lin3e695_base lin3e695_drop lin3e717_cap lin3e720_law lin3i24_root lin3x05_guard lin3x05_one lin3x05_slot lin3xe3_num lin3xe3_walk.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt passGaps upperP slots tollL AP KR lin3xe3_walk.lean2Rear secondOut lin3e540_touch.atDate.
Local Notation low k := (lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation contact := lin3x05_guard.contact.
Definition lean2Band k : Prop := let X:=(4^Z.of_nat (upperP k))%Z in (863*X<=100*contact k /\ 1000*contact k<=8656*X)%Z.
Definition lean2Bottom k U : list run :=
 let P:=upperP k in let C:=rootDate k in let u:=S (finalCall C) in
 trailRuns [sixGap P] (lin3xe3_walk.lean2Rear P (contact k) (lin3e720_law.placed k u) (runsB P (Some (lin3e720_law.merged k u)) (secondOut k C U))).
Definition rootAtB n (B:list run) dst :=
 let k:=level n in let C:=S (rootDate k) in let d:=low k in let r:=seed k in
 exists R w,onRoot n R C w dst /\ kept d r C (markerAt 2 C) R w B.
Lemma big_up k : 7<=k -> 976<=upperP k.
Proof. intro K. exact (proj1 (proj1 (lin3e42_fast.regA_PL k 1 ltac:(lia)))). Qed.
Lemma toll_three P : lin3e38_sz.RegSz P -> (tollL P<=3*AP P)%Z.
Proof.
 intro R. pose proof (lin3e38_sz.AP_R P R) as A. pose proof (lin3e38_sz.UK_R P R) as B. pose proof (lin3e108_end.UKg_C P) as U.
 pose proof (lin3e38_sz.L_A P R) as L. pose proof (lin3e38_sz.n_A P R) as N0. pose proof (lin3e38_sz.A_big P R) as Bg.
 change (tollL P) with (lin3d25_window.UoN P+lin3s6_kd.KdC P)%Z. lia.
Qed.
Section Contact.
Variables (k C:nat).
Hypothesis K : 7<=k.
Hypothesis F : lin3e548_cut.firstOver k C.
Hypothesis Odd : C mod 2=1.
Local Notation d := (low k).
Local Notation r := (seed k).
Local Notation m := (markerAt 2 C).
Local Notation x := (valueAt d r C m).
Hypothesis Pr : (AP (dP d)<x<tollL (dP d))%Z.
Lemma half_facts : m=S (C/2) /\ C/2<C /\ C/2<=C-1 /\ C=S (C-1) /\ m<=C /\ 2*m=S C.
Proof using K Odd.
 unfold markerAt. pose proof (Nat.div_mod C 2 ltac:(discriminate)) as E. rewrite Odd in E.
 assert ((C+1)/2=S (C/2)) by (symmetry;apply (Nat.div_unique _ 2 _ 0);lia). lia.
Qed.
Lemma early_bounds i : i<m -> (dlo d<=valueAt d r C i<=AP (dP d))%Z.
Proof.
 intro I. destruct (bottom_ready k K) as [V Rap]. pose proof V as (D & Reg & Cap & Low).
 destruct half_facts as (E1 & E2 & E3 & E4 & _ & _).
 split;[exact (floor_value _ _ C i V ltac:(lia))|].
 refine (Z.le_trans _ _ _ (mark_order _ _ C i C (C/2) D Cap ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) _).
 pose proof Pr as Q. rewrite E1 in Q. rewrite (lin3e717_cap.mark_across _ _ C (C/2) D E2) in Q.
 pose proof (lin3e665_align.aged_mark d r (C-1) (C/2) D E3) as Ag. rewrite <-E4 in Ag.
 pose proof (floor_value _ _ (C-1) (C/2) V E3) as Fl.
 pose proof (proj1 (proj2 (proj2 (proj2 D)))) as LO.
 destruct Rap as (Lam & Kap & _). pose proof (toll_three _ Reg) as T3.
 revert Ag Q. generalize (valueAt d r C (C/2)). revert Fl. generalize (valueAt d r (C-1) (C/2)). intros w Fl v Ag Q.
 assert (W0:(0<=w)%Z) by (exact (Z.le_trans _ _ _ LO Fl)).
 assert (X:(16*w<=v)%Z) by (clear - Ag Lam Kap W0;nia). clear - X Q T3 W0. lia.
Qed.
Lemma early_paid : lin3e594_pass.paidSteps d r C m /\ lin3e664_solid.intact d r (S C) m.
Proof.
 destruct (bottom_ready k K) as [V _]. pose proof (proj1 (proj2 (proj2 (proj2 (proj1 V))))) as LO.
 destruct (lin3e323_land.bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & _ & Gap).
 split.
 - intros i I. split;[exact (Z.le_trans _ _ _ LO (proj1 (early_bounds i I)))|].
   exact (bottom_land k C C i K F (le_n _) (Nat.lt_le_incl _ _ I) (early_bounds i I)).
 - unfold lin3e664_solid.intact,lin3e544_head.solid,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (early_bounds i ltac:(lia))).
Qed.
Lemma root_residue : (x mod lin3e9_inv.mZ (dh d)=dc d)%Z.
Proof.
 pose proof (bottom_age k C K F) as Age. destruct half_facts as (E1 & E2 & E3 & E4 & E5 & E6).
 rewrite bottom_price by lia. exact (proj2 (lin3e504_class.marker_class k (S C) m ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Lemma root_drop : (863*4^Z.of_nat (dP d)<=100*x)%Z -> (1000*x<=8656*4^Z.of_nat (dP d))%Z -> lin3e675_drop.dropAt d x (dP d-1).
Proof.
 intros Lo Hi. pose proof (big_up k K) as Big. change (upperP k) with (dP d) in Big.
 destruct (lin3xe3_num.band_facts (dP d) x Big Lo Hi) as (_ & _ & _ & (R1 & R2) & _).
 destruct (lin3e695_drop.aligned_drop d x (lin3e695_base.root_lined k K) root_residue Pr) as [Hd _].
 apply (lin3e675_drop.wide_drop d x _ (lin3e679_cfz.bottom_wide k K)).
 split;[lia|]. split;[lia|]. split;[exact root_residue|].
 split.
 - change (Z.of_N (9*N.of_nat (dP d-1)+108+3)<=x-tollL (dP d)+tollL (dP d-1))%Z. lia.
 - exact R2.
Qed.
End Contact.
Theorem root_lean2 n U c : let k:=level n in
 7<=k -> rootDate k mod 4=3 -> lean2Band k -> atRoot n U c -> exists dst,c -[tm]->+ dst /\ rootAtB n (lean2Bottom k U) dst.
Proof.
 intros k K Ph (Lo & Hi) (Arr & Rear & _). set (C:=rootDate k) in *. pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 assert (Odd:C mod 2=1).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). symmetry. apply (Nat.mod_unique _ 2 (2*(C/4)+1));lia. }
 set (d:=low k) in *. set (r:=seed k) in *. set (m:=markerAt 2 C) in *. set (P:=dP d).
 destruct (landed_fields n C c _ K F Arr Rear) as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 pose proof (lin3i24_root.third_slots k C ltac:(lia) L12 Ph) as S1. cbv zeta in S1.
 set (u:=S (finalCall C)) in *. rewrite S1 in Vis. injection Vis as EM EG Ea Eb. subst G a b. clear EM.
 assert (Ex:contact k=valueAt d r C m) by reflexivity.
 pose proof (big_up k K) as Big. change (upperP k) with P in Big,Lo,Hi,At. rewrite Ex in Lo,Hi.
 destruct (lin3xe3_num.band_facts P (valueAt d r C m) Big Lo Hi) as (Pr & _).
 destruct (early_paid k C K F Odd Pr) as [Pay New]. fold d r m in Pay,New.
 pose proof (root_drop k C K F Odd Pr Lo Hi) as Dr.
 destruct (half_facts k C K Odd) as (_ & _ & _ & _ & MC & _). fold m in MC.
 pose proof (lin3xe3_walk.slot_lean2 d r C m (lin3e720_law.placed k u) (Some (lin3e720_law.merged k u)) T (proj1 (bottom_ready k K)) Big MC I Pay Lo Hi Dr) as Up.
 fold P in Up. pose proof (root_cash k C ltac:(lia)) as Cash. fold d r in Cash. rewrite Cash in Up.
 destruct (free_walk n (lin3e91_chain.Fb1R (S n)) T C _ c _ _ (root_room' n C K F) At Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold rootAtB. fold k C d r. rewrite (lin3x05_slot.mark_odd C Odd). fold m.
 eexists. eexists. split;[exact End|]. split;[exact New|].
 unfold lean2Bottom. fold C u. change (upperP k) with P. rewrite Ex,<-Out. unfold afterLean. cbn [runsZ runsA runsB]. fold P. rewrite lin3e323_base.split_trail. reflexivity.
Qed.
