From L3 Require lin3d25_window lin3d32_climb lin3d39_inst lin3m2_rcfg lin3s13_konst lin3s2_train lin3s9_uo.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d16_comp lin3d25_comp lin3d25_train lin3d27_death lin3e22_fam lin3e22_chk lin3e22_stop lin3e23_body.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Notation p4 k := (4 ^ N.of_nat k)%N.
Record cst := { cUA : Z; cUB : Z; cCA : Z; cCB : Z; cTA : Z; cTB : Z; cKd : Z }.
Definition cstOK (p : nat) (c : cst) : bool :=
  (lin3s9_uo.UoQ (S p) =? cUA c) && (lin3s9_uo.UoQ p =? cUB c) &&
  (lin3s13_konst.cAN13 (S p) =? cCA c) && (lin3s13_konst.cAN13 p =? cCB c) &&
  (lin3s13_konst.TN13 (S p) =? cTA c) && (lin3s13_konst.TN13 p =? cTB c) && (lin3s13_konst.KdF13 p =? cKd c).
Lemma cstOK_ok p c : (1 <= p)%nat -> cstOK p c = true ->
  Uout (S p) = cUA c /\ Uout p = cUB c /\ cA (S p) = cCA c /\ cA p = cCB c /\
  Tthr (S p) = cTA c /\ Tthr p = cTB c /\ Kd p = cKd c.
Proof.
  intros Hp H. unfold cstOK in H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end.
  rewrite <- !lin3d25_window.UoN_eq, <- !lin3s9_uo.UoQ_eq.
  rewrite !lin3d39_inst.cAN_eq by lia. rewrite <- !lin3s13_konst.cAN13_eq.
  rewrite <- !lin3d25_window.TN_eq, <- !lin3s13_konst.TN13_eq.
  rewrite <- lin3m2_rcfg.KdF_eq, <- lin3s13_konst.KdF13_eq.
  repeat split; assumption.
Qed.
Lemma mmem_S Q e : 1 <= 2 ^ muZ Q - cA Q - 3 * e ->
  Z.of_nat (S (lin3s2_train.mmem Q e)) = 2 ^ muZ Q - cA Q - 3 * e.
Proof. unfold lin3s2_train.mmem. intro H. lia. Qed.
Definition mok (U T e e' : Z) : bool := (e <=? - T) && Z.even e && (0 <=? U + e) && (0 <=? e' + U).
Lemma mok_ok U T e e' : mok U T e e' = true -> e <= - T /\ Z.even e = true /\ 0 <= U + e /\ 0 <= e' + U.
Proof.
  unfold mok. intro H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end. auto.
Qed.
Section Seq.
Variables (p : nat) (c : cst) (K : lev) (kap : nat) (gA0 gB0 NA NB : Z).
Definition WA : Z := 2 ^ Z.of_nat (2 * S p + 3).
Definition WB : Z := 2 ^ Z.of_nat (2 * p + 3).
Definition stA (a b : Z) : Z := 4 * a + ((WB - cCB c - 3 * b) - WA) + cCA c.
Definition stB (b a' : Z) : Z := 4 * b + ((WA - cCA c - 3 * a') - WB) + cCB c.
Fixpoint zAB (i : nat) : Z * Z :=
  match i with
  | O => (gA0 - cUA c, gB0 - cUB c)
  | S i' => let '(a, b) := zAB i' in let a' := stA a b in (a', stB b a')
  end.
Definition zA (i : nat) : Z := fst (zAB i).
Definition zB (i : nat) : Z := snd (zAB i).
Lemma zA_S i : zA (S i) = stA (zA i) (zB i).
Proof. unfold zA, zB. cbn [zAB]. destruct (zAB i) as [a b]. reflexivity. Qed.
Lemma zB_S i : zB (S i) = stB (zB i) (zA (S i)).
Proof. unfold zA, zB. cbn [zAB]. destruct (zAB i) as [a b]. reflexivity. Qed.
Definition IZ : Z := 4 * (gA0 - cUA c) + (gB0 - cUB c).
Theorem cb_inv i : 4 * zA i + zB i = IZ.
Proof.
  induction i as [|i IH]; [reflexivity|]. rewrite zB_S, zA_S. unfold stB, stA. unfold IZ in *. lia.
Qed.
Definition gdZ : Z := 2 * 4 ^ Z.of_nat (S p) - 2.
Definition eAeZ (i : nat) : Z := 4 * zA i + (gdZ - WA) + cCA c.
Definition GZ (i : nat) : Z := cUA c + eAeZ i.
Definition ccZ : Z := EvF K + 2 - 2 * 4 ^ Z.of_nat (S p) - cUA c - gdZ + WA - cCA c.
Definition xZ (i : nat) : Z := EvF K - (GZ i - 2) - 2 * 4 ^ Z.of_nat (S p).
Lemma xZ_eq i : xZ i = ccZ - 4 * zA i.
Proof. unfold xZ, GZ, eAeZ, ccZ. lia. Qed.
Definition xqN (i : nat) : N := xs (x0Kap kap) (DKap kap) (S i).
Definition n3Z (i : nat) : Z := aK p K (xqN i) (Z.to_N (GZ i)) - 2.
Definition eBeZ (i : nat) : Z := 4 * zB i + (n3Z i - WB) + cCB c.
Definition FbZ (i : nat) : Z := eBeZ i - cKd c.
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Definition affOK (i : nat) : bool :=
  mok (cUA c) (cTA c) (zA i) (zA (S i)) && mok (cUB c) (cTB c) (zB i) (zB (S i)) &&
  (1 <=? WB - cCB c - 3 * zB i) && (1 <=? WA - cCA c - 3 * zA (S i)) && (1 <=? WA - cCA c - 3 * zA i).
Lemma affOK_ok i : affOK i = true ->
  (zA i <= - cTA c /\ Z.even (zA i) = true /\ 0 <= cUA c + zA i /\ 0 <= zA (S i) + cUA c) /\
  (zB i <= - cTB c /\ Z.even (zB i) = true /\ 0 <= cUB c + zB i /\ 0 <= zB (S i) + cUB c) /\
  1 <= WB - cCB c - 3 * zB i /\ 1 <= WA - cCA c - 3 * zA (S i) /\ 1 <= WA - cCA c - 3 * zA i.
Proof.
  unfold affOK. intro H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
  repeat split; try assumption; try (apply mok_ok in H; tauto);
    match goal with H0 : mok (cUB c) _ _ _ = true |- _ => apply mok_ok in H0; tauto end.
Qed.
Lemma z_eq m : (forall i, (i < m)%nat -> affOK i = true) ->
  forall i, (i <= m)%nat -> eA p gAn gBn i = zA i /\ eB p gAn gBn i = zB i.
Proof.
  intros HAf. destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  induction i as [|i IH]; intro Hi.
  - unfold eA, eB, zA, zB. cbn [eAB zAB fst snd]. unfold eA0, eB0. rewrite EUA, EUB. lia.
  - destruct (IH ltac:(lia)) as [Ea Eb].
    destruct (affOK_ok i (HAf i ltac:(lia))) as (_ & _ & H3 & H4 & _).
    assert (EA' : eA p gAn gBn (S i) = zA (S i)).
    { rewrite eA_S. unfold HA, mB. rewrite stepm_eq, mmem_S; rewrite ?Ea, ?Eb, ?ECA, ?ECB; unfold muZ.
      - rewrite zA_S. unfold stA, WA, WB. reflexivity.
      - exact H3. }
    split; [exact EA'|].
    rewrite eB_S. unfold HB, mA. rewrite stepm_eq, mmem_S; rewrite ?EA', ?Eb, ?ECA, ?ECB; unfold muZ.
    + rewrite zB_S. unfold stB, WA, WB. reflexivity.
    + exact H4.
Qed.
Definition spC (i : nat) (a b : Z) (x Fb : N) : bool :=
  let eAe := 4 * a + (gdZ - WA) + cCA c in
  let G := cUA c + eAe in
  let n3 := aK p K x (Z.to_N G) - 2 in
  let eBe := 4 * b + (n3 - WB) + cCB c in
  mok (cUA c) (cTA c) a eAe && (6 <=? G) && (EvF K - (G - 2) =? Z.of_N (x + 2 * p4 (S p))) &&
  (4100 <=? Fb)%N && (0 <=? gK p K x Fb) && (0 <=? n3) &&
  mok (cUB c) (cTB c) b eBe && (cKd c <=? eBe) &&
  (NB <=? (if Nat.eqb i 0 then n3 else WA - cCA c - 3 * zA 1)) &&
  (NA <=? WB - cCB c - 3 * zB 0) && (1 <=? WB - cCB c - 3 * zB 0).
Definition spOK (i : nat) (Fb : N) : bool := spC i (zA i) (zB i) (xqN i) Fb.
Theorem cyc_ok k0w jw j0 k Fb : winsB p k0w jw kap j0 = true -> (1 <= kap)%nat -> (kap + 2 <= S p)%nat ->
  (2 * S k + kap + 2 <= S p)%nat -> (forall i, (i < k)%nat -> affOK i = true) -> spOK k Fb = true ->
  CycOK p gAn gBn (Z.to_nat NA) (Z.to_nat NB) k (xqN k) Fb /\
  FbN p gAn gBn k (xqN k) = Z.to_N (FbZ k).
Proof.
  intros HW Hk HP Hj HAff HS.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  destruct (kOK_ok p K HK) as (EE & Ea & Eg).
  pose proof (z_eq k HAff) as HZ. destruct (HZ k (le_n k)) as [EAk EBk].
  unfold spOK, spC in HS. cbv zeta in HS.
  fold (eAeZ k) in HS. fold (GZ k) in HS. fold (n3Z k) in HS. fold (eBeZ k) in HS.
  repeat (apply andb_prop in HS as [HS ?]).
  repeat match goal with
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : mok _ _ _ _ = true |- _ => apply mok_ok in H
  end.
  assert (F1 : eAend p gAn gBn k = eAeZ k).
  { unfold eAend. rewrite stepm_eq, EAk, ECA. unfold gd. rewrite lin3d32_climb.six_Lp. unfold muZ, eAeZ, gdZ, WA. reflexivity. }
  assert (F2 : GN p gAn gBn k = Z.to_N (GZ k)).
  { unfold GN. rewrite F1, EUA. reflexivity. }
  assert (F3 : n3 p gAn gBn k (xqN k) = Z.to_nat (n3Z k)).
  { unfold n3. rewrite Ea, F2. reflexivity. }
  assert (F4 : eBend p gAn gBn k (xqN k) = eBeZ k).
  { unfold eBend. rewrite stepm_eq, EBk, F3, ECB. rewrite Z2Nat.id by assumption. unfold muZ, eBeZ, WB. reflexivity. }
  split.
  2: { unfold FbN. rewrite F4, EKd. reflexivity. }
  constructor.
  - intros i Hi. destruct (HZ i ltac:(lia)) as [E1 _]. destruct (HZ (S i) ltac:(lia)) as [E2 _].
    destruct (affOK_ok i (HAff i Hi)) as ((A1 & A2 & A3 & A4) & _).
    unfold mOK. rewrite <- eA_S, E1, E2, ETA, EUA. auto.
  - unfold mOK. fold (eAend p gAn gBn k). rewrite F1, EAk, ETA, EUA. repeat split; assumption.
  - rewrite F2.
    apply (counter_all p k0w jw kap j0 HW Hk HP (S k) Hj (Z.to_N (GZ k)) Fb).
    + lia.
    + assumption.
    + rewrite EE. fold (xqN k).
      match goal with H : EvF K - (GZ k - 2) = _ |- _ => rewrite <- H end. lia.
    + fold (xqN k). rewrite Eg. assumption.
  - intros i Hi. destruct (HZ i ltac:(lia)) as [_ E1]. destruct (HZ (S i) ltac:(lia)) as [_ E2].
    destruct (affOK_ok i (HAff i Hi)) as (_ & (A1 & A2 & A3 & A4) & _).
    unfold mOK. rewrite <- eB_S, E1, E2, ETB, EUB. auto.
  - unfold mOK. fold (eBend p gAn gBn k (xqN k)). rewrite F4, EBk, ETB, EUB.
    match goal with H : _ /\ _ /\ _ /\ 0 <= eBeZ k + _ |- _ => destruct H as (A1 & A2 & A3 & A4) end. auto.
  - rewrite F4, EKd. assumption.
  - destruct k as [|k'].
    + cbn [seq map app hd]. rewrite F3.
      match goal with H : NB <= (if Nat.eqb 0 0 then _ else _) |- _ => cbn [Nat.eqb] in H end. lia.
    + cbn [seq map app hd]. unfold HB, mA.
      destruct (HZ 1%nat ltac:(lia)) as [E1 _].
      destruct (affOK_ok O (HAff O ltac:(lia))) as (_ & _ & _ & A4 & _).
      pose proof (mmem_S (S p) (eA p gAn gBn 1)) as M. rewrite E1, ECA in M. unfold muZ in M. fold WA in M.
      specialize (M A4).
      rewrite E1.
      match goal with H : NB <= (if Nat.eqb (S k') 0 then _ else _) |- _ => cbn [Nat.eqb] in H end. lia.
  - unfold HA, mB. destruct (HZ O ltac:(lia)) as [_ E0].
    pose proof (mmem_S p (eB p gAn gBn 0)) as M. rewrite E0, ECB in M. unfold muZ in M. fold WB in M.
    rewrite E0.
    match goal with H : 1 <= WB - cCB c - 3 * zB 0 |- _ => specialize (M H) end. lia.
Qed.
Fixpoint affL (n : nat) (a b : Z) : bool :=
  match n with
  | O => true
  | S n' => let a' := stA a b in let b' := stB b a' in
            mok (cUA c) (cTA c) a a' && mok (cUB c) (cTB c) b b' &&
            (1 <=? WB - cCB c - 3 * b) && (1 <=? WA - cCA c - 3 * a') && (1 <=? WA - cCA c - 3 * a) && affL n' a' b'
  end.
Lemma affL_ok n : forall i0, affL n (zA i0) (zB i0) = true -> forall i, (i0 <= i < i0 + n)%nat -> affOK i = true.
Proof.
  induction n as [|n IH]; intros i0 H i Hi; [lia|].
  cbn [affL] in H. cbv zeta in H. rewrite <- zA_S, <- zB_S in H. apply andb_prop in H as [H1 H2].
  destruct (Nat.eq_dec i i0) as [->|Hne]; [exact H1|]. apply (IH (S i0) H2). lia.
Qed.
Definition FbQ (k0 : nat) (Fb0 : N) (d : nat) : N := match d with O => Fb0 | S d' => Z.to_N (FbZ (k0 + d')) end.
Fixpoint spL (n i : nat) (a b : Z) (x Fb : N) : bool :=
  match n with
  | O => true
  | S n' =>
    spC i a b x Fb &&
    spL n' (S i) (stA a b) (stB b (stA a b)) (16 * x - DKap kap)%N
        (Z.to_N (4 * b + ((aK p K x (Z.to_N (cUA c + (4 * a + (gdZ - WA) + cCA c))) - 2) - WB) + cCB c - cKd c))
  end.
Lemma spL_ok n : forall i Fb, spL n i (zA i) (zB i) (xqN i) Fb = true ->
  forall d, (d < n)%nat -> spOK (i + d) (FbQ i Fb d) = true.
Proof.
  induction n as [|n IH]; intros i Fb H d Hd; [lia|].
  cbn [spL] in H. apply andb_prop in H as [H1 H2].
  rewrite <- zA_S, <- zB_S in H2.
  change (16 * xqN i - DKap kap)%N with (xqN (S i)) in H2.
  change (Z.to_N (4 * zB i + ((aK p K (xqN i) (Z.to_N (cUA c + (4 * zA i + (gdZ - WA) + cCA c))) - 2) - WB) + cCB c - cKd c))
    with (Z.to_N (FbZ i)) in H2.
  destruct d as [|d]; [rewrite Nat.add_0_r; exact H1|].
  pose proof (IH (S i) _ H2 d ltac:(lia)) as G. replace (i + S d)%nat with (S i + d)%nat by lia.
  destruct d as [|d]; cbn [FbQ] in G |- *.
  - rewrite !Nat.add_0_r in *. exact G.
  - replace (i + S d)%nat with (S i + d)%nat by lia. exact G.
Qed.
Definition bodyB (k0 n : nat) (Fb0 : N) : bool :=
  affL (k0 + n - 1) (gA0 - cUA c) (gB0 - cUB c) && spL n k0 (zA k0) (zB k0) (xqN k0) Fb0.
End Seq.
