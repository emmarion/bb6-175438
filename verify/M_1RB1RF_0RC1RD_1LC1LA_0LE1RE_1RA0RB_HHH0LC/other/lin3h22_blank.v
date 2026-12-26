From L3 Require lin3e227_room lin3e38_lvl lin3e40_l3 lin3e42_fast lin3e525_tick lin3h22_values.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3e223_place lin3e508_dist lin3e560_gap lin3h17_e512_turn lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e213_train lin3h18_touch lin3h20_cycle.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma fresh_ready ka p tok : 3<=ka -> 2*Pnx (upperP ka)+5<=p -> strongPrice p tok ->
 lin3e525_tick.readyGap (lin3e41_fin.d3K ka 0 0 0) ([],N.of_nat (tok-2),None,None).
Proof.
 intros K HP [Lo _].
 change (lin3e34_tr.B0of (Pnx (upperP ka)) (lin3e40_l3.M3K ka)<=Z.of_N (N.of_nat (tok-2)))%Z.
 apply lin3e227_room.large_B0.
 - exact (lin3e42_fast.regA_PL ka 2 K).
 - unfold lin3e40_l3.M3K.
   pose proof (Z.mul_div_le (4^Z.of_nat (lin3e38_lvl.PL ka 2)-(12*Z.of_nat (lin3e38_lvl.PL ka 2)+16)) 4 ltac:(lia)) as A.
   change (Z.of_nat (Pnx (upperP ka))) with (Z.of_nat (lin3e38_lvl.PL ka 2)). lia.
 - set (C:=Pnx (upperP ka)) in *.
   pose proof (quad_le (S (S (S (S (S (S (C+C))))))) (S p) ltac:(lia)) as A.
   rewrite !fourS,quad_plus in A. rewrite fourS in Lo.
   pose proof (quad_pos C) as B. rewrite nat_N_Z.
   assert (X:(1<=p4 C*p4 C)%Z) by (apply (Z.mul_le_mono_nonneg 1 _ 1);lia).
   revert A X Lo. generalize (p4 C*p4 C)%Z. generalize (p4 p). intros a b A X Lo. lia.
Qed.
Lemma amount_calls ka :
 callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)=@lin3h22_values.amountAt true ka 1 /\
 callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)=@lin3h22_values.amountAt true ka 2 /\
 callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)=@lin3h22_values.amountAt true ka 3.
Proof. rewrite !call_amount. unfold lin3h22_values.amountAt. split;[reflexivity|]. split;reflexivity. Qed.
