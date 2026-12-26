(* lin3xs6_z_x38_three: lin3x38_three WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x38_three. *)
From L3 Require lin3e134_tok lin3e257_budget lin3e308_gate lin3e308_test lin3e395_band lin3e787_stop lin3h92_meter lin3h94_tail lin3v04_band lin3v04_pass lin3xs6_z_v04_pass lin3v20_room lin3v20_tail4 lin3x07_site lin3xs6_z_x07_site lin3x28_fsite lin3x28_ftrail lin3xs6_z_x28_ftrail lin3x28_full lin3xs6_z_x28_full lin3x38_tser lin3x38_tsite.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e36_res lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3x38_three.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section Three.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S kk)).
Local Notation ii := (lin3e36_res.i0K ka+(lin3h94_tail.trailIndexO ka true hh-2)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Local Notation frontFull := (lin3xs6_z_x28_full.frontFull n).
Local Notation qeFull := (lin3xs6_z_x28_full.qeFull n).
Definition threeBand : Prop :=
 lin3e787_stop.stopSpec ka jj dd lin3e787_stop.CrossThree /\
 ((2^pK ka<=1280*Yq ka ii (1+S dd))%Z \/ (4*2^pK ka<=3840*Yq ka ii (2+S dd))%Z).
Lemma three_bandO : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> threeBand -> lin3x28_fsite.fullBandO n true QL.
Proof.
 intros K FD ((_ & M & _) & _). unfold lin3x28_fsite.fullBandO. cbv zeta.
 pose proof (lin3e308_test.four_valid _ _ _ (lin3v20_tail4.large_line true n QL FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+2) (S dd) ltac:(clear - K;lia) V) M) as P.
 unfold lin3e308_gate.amount in P.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V) as E.
 destruct (lin3v04_band.deficit_Y ka (jj+2) (2+S dd) ltac:(clear - K;lia) ltac:(clear;lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in P.
 refine (lin3v04_band.edge_full _ _ z _ (proj1 (lin3e134_tok.A_big ka ltac:(clear - K;lia))) (lin3e134_tok.u_le ka ltac:(clear - K;lia)) U H3 _).
 clear - P K. pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)). lia.
Qed.
Theorem pass_threeF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> threeBand ->
 lin3xs6_z_x07_site.passF n (wid n) frontFull qeFull.
Proof.
 intros Irr K9 FD B FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 pose proof B as (Test & Ar).
 destruct (lin3x38_tsite.tail_threeO true n FbN QL Rr c FD Count Room2 Fit Test Ar (three_bandO K FD B) Bs)
   as (g & cr & Rt & mid & Run & Pay & H & At & (Rg & Cg & Bc & Cr & Rs)).
 destruct (lin3x38_tser.series_threeO true n QL g FD Room2 Test Ar Pay) as ((Ser & _ & Sm & _) & (_ & Xa & _ & _) & _).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 destruct (lin3xs6_z_x28_ftrail.full_exitO true n FbN hh _ (S dd) g cr Rt Rr mid Ev Lc ltac:(clear - K;lia) Xa N0 Ser
   Sm U2 Pay Rg Cg Bc Cr Rs H At) as (dst & Run2 & Md).
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 rewrite lin3xs6_z_x28_full.raw_full. unfold lin3xs6_z_x28_full.frontFull. revert Md. unfold lin3xs6_z_v04_pass.mergedR.
 destruct (Nat.even u2);intro Md;exact Md.
Qed.
End Three.
