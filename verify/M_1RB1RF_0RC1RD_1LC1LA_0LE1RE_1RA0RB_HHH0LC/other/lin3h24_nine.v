From L3 Require lin3e229_hit lin3e257_exit lin3e257_gate lin3e271_full lin3e288_reserve lin3e34_tr lin3e39_inst lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3h22_values lin3h24_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e257_gate lin3e41_fin lin3e39_inst lin3e257_exit lin3e514_deficit lin3e34_tr lin3e525_tick lin3h22_values lin3e229_hit lin3e288_reserve lin3e271_full lin3h24_row.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma outR_three ka kc jc kk r n : lin3e257_gate.outR (d3K ka kc jc kk) r n=exitR lam3 (kap3K ka) r n.
Proof. unfold lin3e257_gate.outR. cbn [d3K dlam dkap]. rewrite lam3_T,kap3K_T. reflexivity. Qed.
Local Opaque lin3e38_k2.kap2K lin3h15_e504_hist.due exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged hold save train_cost hitValue lin3e230_cost.thirdGap lin3e257_div.token.
Lemma hit_bounds P b c d : (2<=P)%nat -> 0<=b -> 0<=c -> 4*b<=4^Z.of_nat P -> 4*c<=4^Z.of_nat P -> b<=d -> 4*d<=4^Z.of_nat P ->
 0<=hitY P b c d.
Proof.
 intros P2 B C Bu Cu O Du. pose proof (linear_quad P P2) as Lq.
 unfold hitY. set (q:=4^Z.of_nat P) in *. assert (Q:0<q) by (apply Z.pow_pos_nonneg;lia).
 assert (0<=q*(d-b)) by (apply Z.mul_nonneg_nonneg;lia). lia.
Qed.
Definition rowTwoState ka (tok:nat) : lst :=
 let C:=upstairs ka in
 let x1:=@amountAt true ka 1 in let x2:=@amountAt true ka 2 in let x3:=@amountAt true ka 3 in
 ([x3;4*x3-3*x2],sixGap C,Some (train_cost C (4*x2-3*x1) (4*x3-3*x2)),Some (save C (N.of_nat (tok-2)) x1 (4*x2-3*x1))).
