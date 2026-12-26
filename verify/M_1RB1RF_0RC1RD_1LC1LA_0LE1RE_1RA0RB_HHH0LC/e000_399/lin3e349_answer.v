From L3 Require lin3e20_zone lin3e251_size lin3e254_affine lin3e254_loop lin3e254_series lin3e257_budget lin3e257_gate lin3e268_profile lin3e272_bounds lin3e274_fields lin3e274_five lin3e275_five lin3e289_level lin3e292_five lin3e294_result lin3e296_guard lin3e341_stored lin3e348_amount lin3e348_fourth lin3e349_prepare lin3e38_lvl lin3e41_fin lin3e41_tow lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e20_zone lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e289_level lin3e268_profile lin3e254_loop lin3e251_size.
From Coq Require Import String.
From L3 Require Import lin3e38_lvl lin3e341_stored lin3e348_amount lin3e292_five lin3e274_five lin3e275_five lin3e349_prepare lin3e348_fourth lin3e254_series lin3e272_bounds lin3e274_fields lin3e254_affine lin3e296_guard lin3e294_result lin3e93_sweep.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition result64 v g :=
 let z:=output 5 3 12 13 3 14 15 0 8 1 1 0 64 (brief (full4 5 v g)) 15 in
 lin3e294_result.finish high5 feed64 z scale256.
Local Opaque lin3e257_exit.exitR fourth_out lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma high_exit v :
 series4 5 v 3 -> outR high5 (shift4 5 2 v) 1=fourth_out 5 v.
Proof.
 intro S0. unfold outR,high5. cbn [higher d4K dlam dkap].
 exact (proj2 (proj2 (proj2 (proj2 (fourth_bounds 5 v S0))))).
Qed.
Local Opaque lin3e292_send.amount lin3e292_send.choice shift4 lin3e271_full.train_cost lin3e274_gap.savedGap lin3e230_cost.thirdGap scale256.
Lemma response v g :
 series4 5 v 3 -> (p4 scale256<=3*Z.of_nat g /\ Z.of_nat g<=96*p4 scale256)%Z ->
 feed64=shift4 5 2 v -> (Z.of_nat g mod 4=0)%Z ->
 fst (result64 v g)=false /\
 window4 scale256 (S (Pnx (PL 5 3))) (snd (result64 v g)-2)%N.
Proof.
 intros S0 [L U] E M.
 pose proof (fourth_window 5 scale256 v g ltac:(clear;lia) S0 sizes_five
    (conj enough_scale last_separation5) L U M) as W.
 pose proof (high_exit v S0) as X.
 unfold result64. cbv zeta. rewrite no_top_visit,E,fourth_fields.
 cbn [lin3e294_result.finish fst snd].
 rewrite X. exact W.
Qed.
