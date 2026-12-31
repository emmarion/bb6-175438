(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk e122_to_i44_rear e134_to_i06_rear e137_to_e293_walk e221_to_e308_gate e227_to_e373_lift e331_to_e709_stage
 e37_to_e127_toti e450_to_xw2_fold e556_to_i44_tape e702_to_xu6_ser e708_to_v21_tight e83_to_e105_model f01_to_xw2_walk e445_to_i49_final
 e724_to_xv5_poly f80_to_xv9_deep.
From L3 Require lin3xt6_route lin3e105_skel.
From L3 Require lin3e705_end.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xm9_core.
(* a lean unit takes a multiple of four out of the gap *)
Import lin3e35_kap lin3e707_token lin3e83_law lin3h94_tail lin3e93_sweep.
Lemma lean_rest k i t g : 3<=k -> (p4 (P0K k)<=Z.of_N (leanGap k i t g))%Z -> (14<tokJ k (i+2) (t+2))%Z ->
 (Z.of_N (leanGap k i t g)<=Z.of_N g)%Z /\ lin3e105_skel.rN (leanGap k i t g)=lin3e105_skel.rN g.
Proof.
 intros K Lr T14. destruct (large_scale k K) as (Big & B1 & B2).
 assert (Pg:(0<Z.of_N (leanGap k i t g))%Z) by lia. unfold leanGap in Pg |- *.
 split;[lia|]. apply lin3e714_reserve.gap_res. lia.
Qed.
End lin3xm9_core.

Module lin3xs8_wroute.
(* A low pass is read by two independent choices. The last gap of its
   trail is wide or lean, and behind the trail is nothing or one older
   word. The registers of all routes take the same steps. *)
Import lin3b2_rle lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e368_origin lin3e35_kap lin3e93_sweep lin3e709_walk lin3e707_token lin3e223_place
 lin3h96_series lin3i03_meter lin3e734_hold lin3xt6_core lin3xt6_route lin3xs8_wcore lin3v21_tight lin3h94_tail lin3xm9_core lin3f27_link lin3v23_word.
(* What a low pass leaves behind the slot: nothing, or one older word. *)
Definition behind k g (old:bool) R Rr :=
 if old then exists cr,lin3v08_bill.fullPrice k g cr /\ den R 0inf=Bword (PK k) cr (den Rr 0inf) else R=Rr.
Theorem slot_read {c} o m (RT:Route c o m) h t g lean old os R Rr :
 let k:=S m+2 in let u:=lin3e705_end.turnsLeftO o m h in let i:=firstIndex o h-2 in
 2*h+16<=cntA m o -> 1<=t -> 2*t<=firstIndex o h+2 ->
 (L6K k<=g)%N -> (Z.of_N g<=64*p4 (upperP k))%Z ->
 (lean=true -> lin3e105_skel.rN g=3) ->
 lastGap k i t g (lin3e705_end.tailSeedO o m+1) u os lean ->
 behind k g old R Rr ->
 lands c o m os R (leavesAt c m (if old then exitW RT (u+2) (t-1) else exitW RT u t)) Rr.
Proof.
 intros k u i N T1 Td Pay Cap Res Gap Back.
 assert (Sm:2*t+2*u<=cntA m o+2).
 { destruct (lin3h94_tail.turns_specO o m h ltac:(lia)) as (_ & E). fold u in E. unfold firstIndex in Td. destruct o;cbn [origin] in Td;lia. }
 assert (K:3<=k) by (unfold k;lia). pose proof (lin3e700_space.space_turnsO o m h N) as U4. fold u in U4.
 pose proof (count_smallO o m) as Cs. fold k in Cs.
 pose proof (head_bit c) as X1. pose proof entry_fit as R0. pose proof (rt_size RT) as Sz. pose proof (seed_small o m) as Tag. fold k in Sz,Tag.
 pose proof (proj1 (proj1 (last_gap k K))) as Glo.
 apply (route_read RT). fold k. intros d0 D0.
 (* A lean last gap has given one object to its word and keeps the residue. *)
 assert (First:exists g',firstWord k g' t (lin3e705_end.tailSeedO o m+1) u 0 (runsL k os) lean /\
   (p4 (P0K k)<=Z.of_N g'<=64*p4 (upperP k))%Z /\ (lin3e105_skel.rN g=3 -> lin3e105_skel.rN g'=3)).
 { destruct lean.
   - destruct Gap as (Ser & T14 & Low). destruct (lean_rest k i t g K Low T14) as (Le & Gr).
     exists (leanGap k i t g). split;[exact (lean_head _ _ _ _ _ _ Ser)|]. split;[lia|]. rewrite Gr. trivial.
   - exists g. split;[exact (conj eq_refl (ex_intro _ os (conj Gap eq_refl)))|]. split;[lia|trivial]. }
 destruct First as (g' & First & Size & Same).
 destruct (trail_front lin3xs6_rel.entry k (lin3f80_f55_rows.head c) (rt_f RT) (rt_w RT) t (lin3e705_end.tailSeedO o m+1) u 0 _ g' lean d0 X1 R0 K ltac:(lia) ltac:(lia) ltac:(lia) Sz
   (Nat.le_0_l _) Size First D0) as (x & obj & len & e & Step & M & C & Eq). rewrite Nat.add_0_r in M.
 set (fr:=if lean then _ else _) in M,C.
 assert (Fv:fr=FV -> x=3).
 { intro F. rewrite F in C. destruct C as [->|[C _]];[|discriminate C]. unfold fr in F. destruct lean;[exact (Same (Res eq_refl))|].
   destruct (lastSide (rt_f RT) u);discriminate F. }
 assert (Rc:lin3e105_skel.rN g=3 -> x=3 \/ fr=F1 /\ x=5).
 { intro Rg. rewrite (Same Rg) in C. exact C. }
 clearbody fr. clear C Same Size First Glo.
 destruct old.
 - destruct Back as (cr & (Rg & _ & Bc & Cr & Res') & Word).
   destruct (lin3h96_series.scales k u K ltac:(lia)) as ((Big & _) & PKe & _ & Mu & Mu4 & Sq & Mv & Cl).
   destruct (older_front (lin3xs6_rel.entry+1) k (lin3f80_f55_rows.head c) (rt_w RT+u*(PK k+3)+t-(lin3e705_end.tailSeedO o m+1)) fr x e cr X1 ltac:(lia) K ltac:(lia) Bc Cr (Rc Rg) M)
     as (e2 & Read & Out).
   do 2 eexists. exists e2. split;[exact (StepM_trans _ _ _ _ _ _ _ Step Read)|]. split;[rewrite (Eq R),Word;reflexivity|].
     pose proof (exit_width RT u 2 (t-1)) as W. fold k in W.
     exists (behindWord fr). eexists. split;[|eexists;split;[exact (fun _=>Res')|exact Out]].
     unfold wordGrowth. clear - W Sz Tag T1 U4 Mu4 Fv. destruct fr;[lia|lia|rewrite (Fv eq_refl);lia].
 - cbn [behind] in Back. subst Rr.
   exists obj,len,e. split;[exact Step|]. split;[exact (Eq R)|].
   pose proof (exit_width RT u 0 t) as W. rewrite Nat.add_0_r in W. fold k in W.
   exists fr. eexists. split;[|exact (ex_intro _ x (conj Fv M))]. lia.
Qed.
End lin3xs8_wroute.
