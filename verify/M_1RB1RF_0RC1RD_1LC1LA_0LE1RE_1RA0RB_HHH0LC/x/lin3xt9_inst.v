(* lin3xt9_inst (part law, shape A): the earlier shorter-child laws are INSTANCES of the visit-level part lin3xt9_core.visitA.
   Each caller only turns its own residue into the seeds (`seeds_root`, `seeds_three`); the visit itself is not re-proved.
   - same_root  : lin3exk_contact.root_child (root's residue c2K, any level k >= 3, any e <= 4096)
   - same_three : lin3e777_child.switch_child (row three's residue c4h, e = 8)
   - same_row   : lin3exk_row.switch_row (row lift at the root scale) from the residue-free lift lin3xt9_row.short_row *)
From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d28_dd lin3s7_blk lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e772_res lin3e774_tail lin3e767_cross lin3e9_inv.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e35_kap lin3e772_index lin3e38_lvl lin3e38_win lin3e38_k2 lin3x05_good lin3e775_drop lin3e525_tick lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law lin3e775_room lin3e775_child lin3e777_clock lin3e777_path lin3e777_bill lin3e777_child.
From L3 Require Import lin3e775_short lin3e775_fit lin3e775_finish lin3e775_walk lin3e38_sz lin3b1_jump lin3e20_zone lin3e35_hcr lin3e774_land lin3e774_third.
From L3 Require Import lin3r_rules lin3r13_psi lin3e40_w4.
From L3 Require lin3xd0_contact lin3e16_turn lin3e0_fastphi lin3xt9_core lin3xt9_row lin3exk_contact lin3exk_row.
Local Open Scope Z_scope.
Local Open Scope Z_scope.

Lemma seeds_root k x : (3<=k)%nat -> x mod mZ (k+5)=c2K k -> lin3xt9_core.seeds (PL k 1) (k+5) x.
Proof.
 intros K R. unfold lin3xt9_core.seeds,lin3xt9_core.seedOK.
 split;[|split]; apply (lin3exk_contact.root_shift k x _ K R).
Qed.
Lemma large_root k : (3<=k)%nat -> (4*(k+5)+10<=PL k 1)%nat.
Proof. intro K. pose proof (P2_ka k K) as J. change (Pnx (PK k)) with (PL k 1) in J. lia. Qed.
Theorem same_root k x a b e :
 let P:=PL k 1 in let h:=(k+5)%nat in let G:=(sixGap P-e)%N in
 (3<=k)%nat -> x mod mZ h=c2K k -> (e<=4096)%N -> overPrice P x -> contactData P x G a b -> switchBand P x ->
 let '(n,T,v):=priceSeek P x in stopped P h (lowStart P x) n T v /\ shorter P a b G n T v.
Proof.
 intros P h G K R E0 High C Band.
 exact (lin3xt9_core.visitA P h x a b e (regPL k 1 K) ltac:(unfold h;lia) (large_root k K)
   (seeds_root k x K R) (conj E0 C) (conj High Band)).
Qed.

Lemma seeds_three k x : (3<=k)%nat -> x mod mZ (k+9)=c4h k -> lin3xt9_core.seeds (PL k 3) (k+9) x.
Proof.
 intros K R. unfold lin3xt9_core.seeds,lin3xt9_core.seedOK.
 split;[|split]; apply (seed_shift k x _ K R).
Qed.
Lemma large_three k : (3<=k)%nat -> (4*(k+9)+10<=PL k 3)%nat.
Proof. intro K. pose proof (P4_ka k K) as J. lia. Qed.
Theorem same_three k x a b :
 let P:=PL k 3 in let h:=(k+9)%nat in let G:=(sixGap P-8)%N in
 (3<=k)%nat -> x mod mZ h=c4h k -> overPrice P x -> switchBand P x ->
 contactData P x G a b ->
 let '(n,T,v):=priceSeek P x in
 stopped P h (lowStart P x) n T v /\ shorter P a b G n T v.
Proof.
 intros P h G K R High Band C. assert (E8:(8<=4096)%N) by lia.
 exact (lin3xt9_core.visitA P h x a b 8 (regPL k 3 K) ltac:(unfold h;lia) (large_three k K)
   (seeds_three k x K R) (conj E8 C) (conj High Band)).
Qed.

From L3 Require Import lin3e15_ucls.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e276_trail.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e11_inv lin3e17_ret lin3e20_asc lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e525_tick lin3e525_pass lin3e40_cross lin3e767_cross lin3e38_sz lin3e223_place lin3e280_gap lin3e672_lean lin3e774_residue lin3e38_lvl lin3e257_measured.
Local Open Scope Z_scope.
Theorem same_row ka w r rs g R :
 let d:=lowD ka w in let P:=dP d in let x:=lastPaid P r rs in
 (3<=ka)%nat -> lin3xd0_row.shortScan d r rs -> x mod mZ (dh d)=dc d -> lin3exk_row.band P x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (lin3e775_slot.shortBack P x g R).
Proof.
 intros d P x K Scan Md Bd Fee.
 change (dh d) with (ka+5)%nat in Md. change (dc d) with (c2K ka) in Md.
 refine (lin3xt9_row.short_row d r rs g R Scan _ _ _ Bd Fee).
 - change (dh d) with (ka+5)%nat. lia.
 - change (dh d) with (ka+5)%nat. change (dP d) with (PL ka 1). exact (large_root ka K).
 - change (dh d) with (ka+5)%nat. change P with (PL ka 1). exact (seeds_root ka x K Md).
Qed.
