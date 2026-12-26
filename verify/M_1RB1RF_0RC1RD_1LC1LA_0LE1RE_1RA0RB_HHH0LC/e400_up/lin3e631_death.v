From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3d25_train lin3e213_train lin3e51_wake lin3r_round lin3w_wipe.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e203_train lin3e201_wake lin3d28_dd lin3e107_cfold lin3e136_fs lin3e197_span lin3e13_turn lin3e52_even lin3e82_word lin3e292_return lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma death_markers p :
 suffix DeathTrain p=trainR (dts (S (S p))) (Dd *> 0inf).
Proof.
 unfold suffix,lin3e197_span.behind.
 replace (S (S p)-1) with (S p) by lia.
 fold (back1 (S p) 0 0inf). rewrite train_id by lia. rewrite dts_dtsN. reflexivity.
Qed.
Definition deathPay q m D B :=
 (1+Z.of_nat (B+trainMass m+15)+64*trainOut q m D+80-4*Z.of_nat (3+(m+q)))%Z.
Lemma death_finish q m D B l c :
 10<=m -> tailState q m D B l (Dd *> 0inf) c ->
 exists a,2<=a /\ Z.of_nat a=deathPay q m D B /\
 c -[tm]->+ backState true (3+(m+q)) l a.
Proof.
 intros A (R & U & X & n & L & E & M & ->).
 set (z:=m+q) in *. set (T:=trainOut q m D) in *.
 assert (RX:Rep (KE,[],z,T) X 2).
 { split;[intro F;rewrite F in L;cbn in L;unfold z in *;lia|]. split;[exact L|].
   split;[reflexivity|]. unfold Eh. change (hv []) with 0%Z. lia. }
 pose proof (four_pos 0).
 assert (F:vend (KE,[],z,T) true 0=Some (KV,[],3+z,(64*T+80)%Z)).
 { unfold vend,lval. rewrite R. change (hv []) with 0%Z. rewrite Z.mul_0_l,Z.add_0_r.
   rewrite (proj2 (Z.leb_le 0 (T+Z.of_nat 2)) ltac:(lia)). change (Z.of_N 0) with 0%Z. rewrite Z.sub_0_r. reflexivity. }
 destruct (freeze_V_blank _ _ _ (3+z) _ ltac:(lia) (vendC_ok _ _ _ _ F) ltac:(lia)
    X 2%N RX l [] n) as (a & Run & Eq).
 change (Z.of_nat a=(Z.of_nat (n+cl KE [] X+2+(15+0))+ (64*T+80)-4*Z.of_nat (3+z))%Z) in Eq.
 exists (S a). split;[lia|]. split;[unfold deathPay;fold T z;lia|].
 unfold lin3w_wipe.CHr in Run. change (rs (repeat Tp a) _) with
   (rs (tl0 (repeat Tp (S a))) (lin3e52_even.fzV (3+z) 0inf)) in Run.
 rewrite rs_tl0_rep in Run. exact Run.
Qed.
