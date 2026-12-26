From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e28_crit lin3e41_tow lin3e288_higher lin3e288_lifts lin3e40_w3 lin3e268_profile.
Import ListNotations.
From L3 Require Import lin3e394_scale lin3e267_class.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fifth_width :
 N.of_nat (2*S (dP (d5K 6 17 18 3))+2)=32154964%N.
Proof.
 pose proof (proj1 six_sizes) as H.
 change (Z.of_nat (S (dP (d5K 6 17 18 3)))=16077481%Z) in H.
 rewrite Nat2N.inj_add,Nat2N.inj_mul. lia.
Qed.
From L3 Require Import lin3e267_landing lin3e424_suffix lin3e424_gate.
Local Open Scope nat_scope.
Definition ad_gates d :=
 forall a,(a<4)%N ->
 adGate (2*S (dP d)+2) (dkc d) (djc d) 0
   (Z.to_N (baseY d)+a*4^N.of_nat (S (dh d)))=true.
Lemma fifth_digit :
 ad_gates (d5K 6 17 18 3).
Proof.
 intros a H. change (adGate (2*S (dP (d5K 6 17 18 3))+2) 17 18 0
   (Z.to_N (baseY (higher 6 (6+9) (6+10) 0 1))+a*4^18)=true).
 rewrite (higher_residue 6 0 1 ltac:(lia) (bound5 6 ltac:(lia)) ltac:(pose proof (P3_ka 6 ltac:(lia));unfold width;lia)).
 set (n:=2*S (dP (d5K 6 17 18 3))+2).
 assert (W:N.of_nat n=32154964%N) by exact fifth_width.
 unfold adGate,adB,crB4,crB. rewrite W.
 assert (A:(a=0 \/ a=1 \/ a=2 \/ a=3)%N) by lia.
 destruct A as [E | [E | [E | E]]];subst a;vm_compute;reflexivity.
Qed.
