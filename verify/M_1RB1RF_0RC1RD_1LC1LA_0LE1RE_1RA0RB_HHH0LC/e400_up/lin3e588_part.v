From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e573_order lin3e570_row lin3e573_land lin3e565_seed lin3e565_tail lin3e579_speed lin3e270_range lin3e581_range lin3e584_row lin3e584_plan lin3e585_origin lin3e581_paid lin3e585_hit lin3e585_marks lin3e585_guard lin3e587_inside lin3e583_four lin3e582_route lin3e588_cost.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition earlyPart k z h :=
 (forall u,u<h -> leftTests k z u) /\
 (forall l,5+4*l<=h -> ~feeReady k (rowIndex z) l ->
   lin3e581_paid.accepts (dP (profile k z)) (hitAt (profile k z) (amount k z) (1+4*l))).
Lemma part_le k z m h : m<=h -> earlyPart k z h -> earlyPart k z m.
Proof.
 intros H [U F]. split;[intros u L;apply U;lia|intros l L;apply F;lia].
Qed.
Lemma part_blocks k z h :
 9<=h -> earlyPart k z h -> beforeAlignment k z (thirdLength h).
Proof.
 intros H [U F]. pose proof (proj1 (third_tail h H)).
 unfold thirdDate in *. split;[intros u L;apply U;unfold maxAge in L;lia|intros l L;apply F;lia].
Qed.
Lemma part_funds k I z h :
 60<=k -> 0<h -> ready k z -> billFor k I z h ->
 earlyPart k z h ->
 forall u,u<h -> rowFund (profile k z) (amount k z) u.
Proof.
 intros K H [C [A L]] [Z0 [J Q]] F u U.
 destruct (profile_ok k z K Z0) as [D R].
 pose proof (proj1 (cost_exact k z h K Z0 L) Q) as B.
 apply (fund_inside _ _ (h-1) u D R (proj1 C) B ltac:(lia)).
 apply (proj2 (early_inside k z (h-1) u K Z0 A (proj1 C) B ltac:(lia))).
 exact (proj1 F u U).
Qed.
Theorem part_charge k z :
 let d:=profile k z in let r:=amount k z in
 60<=k -> z<=k -> ready k z -> earlyPart k z 5 ->
 (forall u,1<=u<=4 -> rowFund d r u) -> initialBill d r.
Proof.
 intros d r K H [C [A _]] [_ F] W.
 destruct (profile_ok k z K H) as [D R].
 destruct (profile_width k z K H) as (J & U0 & _).
 set (i:=rowIndex z) in *.
 pose proof (row_hit d r 1 R (proj1 C) (fun h L=>W h ltac:(lia))) as Q.
 split;[exact W|]. split;[|exact (proj2 Q)].
 apply (accepted_route _ _ _ Q).
 destruct (le_dec (k+2*i+16) (speed (S i)*(1+2*0+3))) as [Y|Y];[|exact (F 0 ltac:(lia) Y)].
 exists (childH k i),(childH k i),0.
 apply (precise_hit k i (rowClass z) (span k i) 0 0 0 r 1 ltac:(lia)
    ltac:(unfold i,rowIndex;lia) J U0 D (W 2 ltac:(lia)) (W 3 ltac:(lia)) (proj1 Q) A).
 change (S (childH k i)<=speed (S i)*1+digits i).
 unfold childH,span,digits. rewrite Nat.mul_add_distr_l in Y. lia.
Qed.
