(* lin3exi_root (exploration): THE LEAN ROOT LAW OFF THE LINE.  Any level (regular or child frame, irr = false), ANY odd root date (1 or 3 mod 4), contact x under the toll with
   4 (toll - x) + 12 <= six P (to leading order 26/3 4^P <= x < 32/3 4^P).  Same conclusion form as lin3xe3_root.root_lean2 (rootAtB). *)
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper.
From L3 Require Import lin3e573_order lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root.
From L3 Require lin3e504_hist lin3e504_class lin3e91_chain lin3e318_three lin3e323_land lin3e323_base lin3e530_ledger lin3e544_head lin3e548_cut lin3e594_pass lin3e664_solid lin3e665_align lin3e672_budget lin3e675_drop lin3e679_cfz lin3e695_base lin3e695_drop lin3e717_cap lin3e720_law lin3i24_root lin3x05_guard lin3x05_one lin3x05_slot lin3xe3_num lin3xe3_walk lin3xe3_root lin3exi_walk lin3v10_slot.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt passGaps upperP slots tollL AP KR lin3exi_walk.leanRear secondOut lin3e540_touch.atDate.
Local Notation low k := (lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation contact := lin3x05_guard.contact.
Definition roomy k : Prop := (contact k<tollL (upperP k) /\ lin3xe3_num.overrun (upperP k) (contact k)<=0)%Z.
Definition leanBottom k U : list run :=
 let P:=upperP k in let C:=rootDate k in let '(_,_,a,b):=slots k C in
 trailRuns [sixGap P] (lin3exi_walk.leanRear P (contact k) (fall (low k) (contact k)) a b (secondOut k C U)).
Lemma odd_four C : C mod 2=1 -> C mod 4=1 \/ C mod 4=3.
Proof.
 intro O. pose proof (Nat.div_mod C 4 ltac:(lia)) as A. pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)) as B. lia.
Qed.
Lemma slots_six k C : 7<=k -> 12<=C -> C mod 2=1 -> exists m a b,slots k C=(m,sixGap (upperP k),a,b).
Proof.
 intros K L O. destruct (odd_four C O) as [M|M].
 - do 3 eexists. exact (lin3v10_slot.slots_one k C L M).
 - do 3 eexists. exact (lin3i24_root.third_slots k C ltac:(lia) L M).
Qed.
Lemma room_over P x : 976<=P -> (lin3xe3_num.overrun P x<=0)%Z -> (AP P<x)%Z.
Proof.
 intros B H. destruct (lin3xe3_num.scales P B) as (w & EX & Pw & L0 & _). pose proof (lin3e108_end.UKg_gen P ltac:(lia)) as U0. pose proof (lin3e108_end.AP_UKg P ltac:(lia)) as A0.
 pose proof (lin3xe3_num.kap_small P) as K0. unfold lin3xe3_num.overrun in H. rewrite lin3xe3_num.six_val,!lin3xe3_num.toll_U in H. lia.
Qed.
Theorem root_leanU n U c : let k:=level n in
 7<=k -> rootDate k mod 2=1 -> roomy k -> atRoot n U c -> exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (leanBottom k U) dst.
Proof.
 intros k K Odd (Hi & Rm) (Arr & Rear & _). set (C:=rootDate k) in *. pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 set (d:=low k) in *. set (r:=seed k) in *. set (m:=markerAt 2 C) in *. set (P:=dP d).
 destruct (landed_fields n C c _ K F Arr Rear) as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 destruct (slots_six k C K L12 Odd) as (m1 & a1 & b1 & S1). pose proof S1 as S2. rewrite S1 in Vis. injection Vis as EM EG Ea Eb. subst G a b.
 assert (Ex:contact k=valueAt d r C m) by reflexivity.
 pose proof (lin3xe3_root.big_up k K) as Big. change (upperP k) with P in Big,Hi,Rm,At. rewrite Ex in Hi,Rm.
 assert (Pr:(AP P<valueAt d r C m<tollL P)%Z) by (split;[exact (room_over P _ Big Rm)|exact Hi]).
 destruct (lin3xe3_root.early_paid k C K F Odd Pr) as [Pay New]. fold d r m in Pay,New.
 pose proof (proj2 (lin3e695_drop.aligned_drop d _ (lin3e695_base.root_lined k K) (lin3xe3_root.root_residue k C K F Odd) Pr)) as Dr.
 fold d r m in Dr. fold P in Dr.
 destruct (lin3xe3_root.half_facts k C K Odd) as (_ & _ & _ & _ & MC & _). fold m in MC.
 pose proof (lin3exi_walk.slot_leanU d r C m _ a1 b1 T (proj1 (bottom_ready k K)) Big MC I Pay Pr Rm Dr) as Up.
 fold P in Up. pose proof (root_cash k C ltac:(lia)) as Cash. fold d r in Cash. rewrite Cash in Up.
 destruct (free_walk n (lin3e91_chain.Fb1R (S n)) T C _ c _ _ (root_room' n C K F) At Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xe3_root.rootAtB. fold k C d r. rewrite (lin3x05_slot.mark_odd C Odd). fold m.
 eexists. eexists. split;[exact End|]. split;[exact New|].
 unfold leanBottom. fold C. rewrite S2. change (upperP k) with P. rewrite Ex,<-Out. unfold afterLean,fall. cbn [runsZ runsA runsB]. fold d P. rewrite lin3e323_base.split_trail. reflexivity.
Qed.
