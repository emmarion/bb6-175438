From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e44_reach.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e15_psi lin3e17_any lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e93_hd0 lin3e93_sweep lin3e107_cons lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e111_item.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ilen1 (it : item) : nat := match it with XO o => olen1 o | XM h => (6 + N.to_nat h)%nat end.
Fixpoint ilen (its : list item) : nat := match its with [] => 0%nat | it :: t => (ilen1 it + ilen t)%nat end.
Lemma ilen_app xs ys : ilen (xs ++ ys) = (ilen xs + ilen ys)%nat.
Proof. induction xs as [|x xs IH]; [reflexivity|]. cbn [app ilen]. rewrite IH. lia. Qed.
Theorem sweep_lawCY its : forall s s', vsweepY s its = Some s' -> StepOKC s (itemsV its) (ilen its) s'.
Proof.
  induction its as [|it t IH]; intros s s' H; cbn [vsweepY] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|cbn [ilen]; lia].
  - destruct (vitemX s it) as [s1|] eqn:E; [|discriminate]. destruct it as [o|h]; cbn [vitemX] in E.
    + pose proof (StepOKC_trans s _ _ s1 _ _ s' (vobjXC_ok s o s1 E) (IH s1 s' H)) as B.
      intros W G HR l n r. destruct (B W G HR l n r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2, G2, n2. split; [exact HR2|].
      split; [|exact Q2]. destruct o; exact R2.
    + exact (StepOKC_trans s _ _ s1 _ _ s' (StepOKC_mk s h s1 E) (IH s1 s' H)).
Qed.
Theorem frontierCS (obj : side -> side) (len : nat) s k Hd q Iv (T : Z) : StepOKC s obj len (k, Hd, q, Iv) ->
  (T mod 4 = 0)%Z -> (T <= Iv)%Z -> (12 * Z.of_nat q <= T + hv Hd * p4 (S q))%Z ->
  forall W G, Rep s W G -> forall l n, exists Z n' c, okG Z /\ (1 <= idx Z)%N /\ length Z = q /\ (Eh Hd Z = T - Z.of_nat c)%Z /\ (c <= 12 * q)%nat /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj 0inf) -[tm]->* cfgK k Hd Z l n' 0inf /\
    (Z.of_nat (n' + cl k Hd Z) + Eh Hd Z = Z.of_nat (n + clS s W + N.to_nat G + len) + Iv)%Z.
Proof.
  intros HS HT HI HL W G HR l n. destruct (HS W G HR l n 0inf) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  pose proof HR1 as (Hne & LW & HH & HE). cbn [cfgS clS] in R1, Q1. rewrite lin3e44_reach.zeros_blank in R1. rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
  destruct (Eh4 Hd W1) as [a Ea]. pose proof (Z_div_mod_eq_full T 4) as ET.
  set (m := Z.to_nat (a - T / 4)). assert (Em : (Z.of_nat m = a - T / 4)%Z) by (unfold m; lia).
  assert (EW : (Ew W1 = Eh Hd W1 + hv Hd * 4 ^ Z.of_nat (S q))%Z) by (unfold Eh; rewrite LW; lia).
  destruct (jump_any (isV k) (kT k) Hd m W1 HH (inOK_k k W1 Hne) Hne ltac:(lia)) as (j & Ej & Lj & _ & RJ).
  set (X := itw j W1) in *. assert (HXne : X <> []) by exact (ne_len' W1 _ Hne Lj).
  assert (HE12 : (12 * Z.of_nat (length X) <= Ew X)%Z) by lia.
  destruct (norm_run (isV k) (kT k) Hd X l (3 * j + n1) 0inf HH (inOK_k k X HXne) HXne HE12) as (RN & A & B & C & D & E & F & _).
  set (t := tnorm (3 * length X) X) in *. set (Zf := itw t X) in *.
  assert (CJ : (3 * j + n1 + cl k Hd X = n1 + cl k Hd W1 + 4 * m)%nat).
  { pose proof (conserve_K k Hd W1 n1 ([S0]^^(4 * m)) k Hd X (3 * j + n1) [] (fun l0 r0 => RJ l0 n1 r0)) as CQ.
    rewrite len_p1 in CQ. cbn [length] in CQ. lia. }
  assert (CN : (3 * t + (3 * j + n1) + cl k Hd Zf = 3 * j + n1 + cl k Hd X + ckW X Zf)%nat).
  { pose proof (conserve_K k Hd X (3 * j + n1) ([S0]^^(ckW X Zf)) k Hd Zf (3 * t + (3 * j + n1)) []
                  (fun l0 r0 => proj1 (norm_run (isV k) (kT k) Hd X l0 (3 * j + n1) r0 HH (inOK_k k X HXne) HXne HE12))) as CQ.
    rewrite len_p1 in CQ. cbn [length] in CQ. lia. }
  exists Zf, (3 * t + (3 * j + n1))%nat, (ckW X Zf).
  split; [exact A|]. split; [exact B|]. split; [lia|]. split; [unfold Eh; rewrite D, C, Lj, LW; lia|]. split; [lia|]. split.
  - eapply evstep_trans; [exact R1|]. unfold cfgK.
    pose proof (RJ l n1 0inf) as RJ'. rewrite lin3e44_reach.zeros_blank in RJ'. eapply evstep_trans; [exact RJ'|].
    rewrite lin3e44_reach.zeros_blank in RN. exact RN.
  - unfold Eh in *. rewrite D, C, Lj, LW in *. lia.
Qed.
