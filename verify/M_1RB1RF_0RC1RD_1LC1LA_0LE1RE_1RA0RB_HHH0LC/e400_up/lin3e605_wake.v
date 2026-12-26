From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3e82_word lin3e107_cfold lin3e51_wakef lin3e98_frz0 lin3e131_frzv3 lin3e138_frz1 lin3e138_frz1c lin3e138_life1 lin3e136_gap lin3e213_train lin3e214_end lin3e401_first lin3e401_scale lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wakePrice q := 4*(mv3 (2*q) q+1)+12*q.
Definition wakeValue q I := ((-I+3*Z.of_nat (bres I)+4+4*p4 q)/2)%Z.
Definition wakeState q p I : sst :=
 (KE,[],q,(wakeValue q I-Z.of_nat (6*Lp p))%Z).
Local Opaque p4 Lp bres.
Lemma wake_space q p I :
 far_scale q p -> enoughV q p I ->
 1<=p /\ (24<=lval [0%nat] q I /\
 lval [0%nat] q I+2*Z.of_nat (wakePrice q)<=4*p4 q)%Z /\
 wakePrice q<=6*Lp p.
Proof.
 intros (P & U & L) (_ & X & Y).
 pose proof (lin3e214_end.scale_square p P) as D.
 pose proof (p4_Lp p) as A. rewrite fourS in A. rewrite (fourS (S p)),(fourS p) in X,Y. rewrite (fourS q) in Y.
 destruct (bres_spec I) as (d & R & B).
 unfold lval. change (hv [0]) with 0%Z. rewrite Z.mul_0_l.
 assert (Z.of_nat q*Z.of_nat q<=9*Z.of_nat p*Z.of_nat p)%Z by nia.
 assert (J:(Z.of_nat (wakePrice q)<=p4 p)%Z).
 { clear - D H U P. unfold wakePrice,mv3. repeat (rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul). lia. }
 pose proof (four_pos p). split;[lia|]. split.
 - split.
   + lia.
   + lia.
 - lia.
Qed.
Theorem counted_one q p I g :
 far_scale q p -> enoughV q p I -> 2<=bres I<=3 ->
 forall W G, Rep (KV,[0],q,I) W G -> forall l n r,
 exists W' G' n', Rep (wakeState q p I) W' G' /\
 cfgS (KV,[0],q,I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S1] *> [S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS (wakeState q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehind1 p g r) /\
 n'+clS (wakeState q p I) W'+N.to_nat G'+length (fb1L p g)=
 n+clS (KV,[0],q,I) W+N.to_nat G+length (fz1L p (Nfz p+g)).
Proof.
 intros S0a V H W G R.
 destruct (wake_space _ _ _ S0a V) as (P & (A & B) & C).
 destruct (landingC KV [0] q I W G R ltac:(lia)) as (X & NE & L & E & D & Run).
 eapply (fin_stepC KV [0] I W G KE [] q (wakeValue q I) (6*Lp p) (wakePrice q)
    X (fun r=>fzB p ([S1] *> [S0]^^(Nfz p+g) *> r)) (fbehind1 p g)
    (fz1L p (Nfz p+g)) (fb1L p g) (fz1_L p _) (fb1_L p g) Run C).
 unfold wakePrice in B,C |- *. rewrite p4_eq in B.
 destruct (frozen1_V_g23_law_hd p P _ g (frz_room0 p) (bres I) 0 X H
   ltac:(lia) NE ltac:(lia) ltac:(rewrite L;lia) ltac:(rewrite L;lia))
   as (Y & k & c & _ & _ & M & F & Cost & Path).
 rewrite L in M,F,Cost.
 exists Y,k,c. split;[intro J;rewrite J in M;cbn [length] in M;destruct S0a;lia|].
 split;[exact M|]. split;[reflexivity|]. split;[|exact (conj Cost Path)].
 unfold wakeValue. rewrite p4_eq. lia.
Qed.
