From L3 Require lin3e17_law lin3e19_can lin3e9_inst.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3d16_epk lin3d16_seeds lin3s7_blk lin3e15_psi lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma blkN_low k : blkN (S k) (N.of_nat k) = repeat pD k ++ [pDp].
Proof.
  induction k as [|k IH]; [reflexivity|]. pose proof (LpN_lin (S k)).
  rewrite blkN_D by lia. replace (N.of_nat (S k) - 1) with (N.of_nat k) by lia. rewrite IH. reflexivity.
Qed.
Lemma fresh_word k n : (2 <= k)%nat -> N.of_nat n + 2 = 46 * LpN k + 15 ->
  blkN n (LpN n - 3) = repeat pA (n - (k + 3)) ++ [pC; pD; pB] ++ repeat pD (k - 1) ++ [pDp].
Proof.
  intros Hk E. pose proof (LpN_lin k) as Hl. set (r := (n - (k + 3))%nat).
  assert (En : n = (r + S (S (S k)))%nat) by (unfold r; lia). rewrite En.
  rewrite lin3e9_inst.blk_tops by (try rewrite !LpN_S; lia). f_equal.
  rewrite (blkN_C (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_D (S k)) by (rewrite !LpN_S; lia).
  rewrite (blkN_B k) by (rewrite !LpN_S; lia).
  cbn [app]. do 3 f_equal. rewrite !LpN_S.
  destruct k as [|k']; [lia|].
  match goal with |- blkN (S k') ?x = _ => replace x with (N.of_nat k') by lia end.
  replace (S k' - 1)%nat with k' by lia. apply blkN_low.
Qed.
Lemma kapP_m1 k n : (2 <= k)%nat -> N.of_nat n + 2 = 46 * LpN k + 15 -> kapG 3 n = N.of_nat n + 1.
Proof.
  intros Hk E. unfold kapG. rewrite (fresh_word k n Hk E).
  rewrite lin3e9_inst.cellsW_repA, !lin3s7_blk.cellsW_app, lin3s7_blk.cellsW_rep. cbn [lin3s7_blk.cellsW lin3s7_blk.ccl].
  pose proof (LpN_lin k). lia.
Qed.
Lemma Tv_repA r : Tv (repeat pA r) + 4 = 4 ^ N.of_nat (S r).
Proof.
  induction r as [|r IH]; [reflexivity|]. cbn [repeat Tv tdg]. rewrite repeat_length.
  rewrite (Nat2N.inj_succ (S r)), N.pow_succ_r'. lia.
Qed.
Lemma NF_repA' k : NF (repeat pA k).
Proof. induction k; [constructor|]. constructor; [reflexivity|assumption]. Qed.
Local Open Scope Z_scope.
Lemma EvF_fam k n : (2 <= k)%nat -> (N.of_nat n + 2 = 46 * LpN k + 15)%N ->
  Ev (blkN n (LpN n - 3)) = 4 ^ Z.of_nat (S n) - 46 * 4 ^ Z.of_nat (S k) - 4.
Proof.
  intros Hk E. rewrite (fresh_word k n Hk E). pose proof (LpN_lin k) as Hl.
  set (r := (n - (k + 3))%nat). destruct k as [|k']; [lia|]. replace (S k' - 1)%nat with k' by lia.
  replace (repeat pA r ++ [pC; pD; pB] ++ repeat pD k' ++ [pDp]) with ((repeat pA r ++ [pC; pD; pB] ++ repeat pD k') ++ [pDp])
    by (rewrite <- !app_assoc; reflexivity).
  rewrite Ev_app by (apply NF_app; split; [apply NF_repA'|]; apply NF_app; split; [repeat constructor | apply lin3e19_can.NF_repD]).
  change (Ev [pDp]) with (-4). rewrite !Tv_app, lin3e19_can.Tv_repD. change (Tv [pC; pD; pB]) with 72%N.
  rewrite !length_app, !repeat_length. cbn [length].
  pose proof (Tv_repA r) as ER.
  assert (ER' : Z.of_N (Tv (repeat pA r)) = 4 * 4 ^ Z.of_nat r - 4).
  { apply (f_equal Z.of_N) in ER. rewrite N2Z.inj_add, N2Z.inj_pow, nat_N_Z, Nat2Z.inj_succ, Z.pow_succ_r in ER by lia. lia. }
  rewrite !N2Z.inj_add, !N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z, ER'. change (Z.of_N 4) with 4. change (Z.of_N 72) with 72. change (Z.of_N 0) with 0.
  replace (Z.of_nat (S n)) with (Z.of_nat r + Z.of_nat k' + 5) by (unfold r; lia).
  replace (Z.of_nat (3 + k')) with (Z.of_nat k' + 3) by lia. replace (Z.of_nat (S (S k'))) with (Z.of_nat k' + 2) by lia.
  rewrite !Z.pow_add_r by lia. change (Z.of_nat 1) with 1. change (4 ^ 1) with 4. change (4 ^ 2) with 16. change (4 ^ 3) with 64. change (4 ^ 5) with 1024. ring.
Qed.
Definition stat2B (p m0 : nat) : bool :=
  (kapG 1 p =? N.of_nat p + 2)%N && (kapG 3 (S p) =? N.of_nat p + 2)%N &&
  (Ev (blkN (S p) (LpN (S p) - 3)) =? 4 ^ Z.of_nat (S (S p)) - 46 * 4 ^ Z.of_nat (S m0) - 4).
Lemma stat2_242 : stat2B 242 1 = true. Proof. vm_compute. reflexivity. Qed.
Theorem stats2 m0 p : (1 <= m0)%nat -> S p = pk (S m0) ->
  kapG 1 p = (N.of_nat p + 2)%N /\ kapG 3 (S p) = (N.of_nat p + 2)%N /\
  Ev (blkN (S p) (LpN (S p) - 3)) = 4 ^ Z.of_nat (S (S p)) - 46 * 4 ^ Z.of_nat (S m0) - 4.
Proof.
  intros Hm E. cbn [pk] in E. destruct (Nat.eq_dec m0 1) as [->|Hm1].
  - cbn in E. replace p with 242%nat by lia. pose proof stat2_242 as H. unfold stat2B in H.
    apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply N.eqb_eq in H1, H2. apply Z.eqb_eq in H3. auto.
  - pose proof (LpN_eq m0) as EL. pose proof (LpN_lin m0) as Hl.
    assert (Ep : (N.of_nat p = 46 * LpN m0 + 12)%N) by lia.
    split; [|split].
    + rewrite (kapP_fam m0 1 p 2) by lia. rewrite tail2 by lia. lia.
    + rewrite (kapP_m1 m0 (S p)) by lia. lia.
    + apply EvF_fam; lia.
Qed.
Section KS.
Variables (p : nat) (c : cst) (gA gB : Z).
Definition stepF (a b : Z) : bool :=
  let a' := stA p c a b in let b' := stB p c b a' in
  mok (cUA c) (cTA c) a a' && mok (cUB c) (cTB c) b b' &&
  (1 <=? WB p - cCB c - 3 * b) && (1 <=? WA p - cCA c - 3 * a') && (1 <=? WA p - cCA c - 3 * a).
Lemma kStop_S f a b k : kStop p c (S f) a b k = if stepF a b then kStop p c f (stA p c a b) (stB p c b (stA p c a b)) (S k) else k.
Proof. reflexivity. Qed.
Lemma kStop_val n : forall fuel j, (j <= n)%nat -> (n - j <= fuel)%nat ->
  (forall i, (j <= i < n)%nat -> stepF (zA p c gA gB i) (zB p c gA gB i) = true) ->
  stepF (zA p c gA gB n) (zB p c gA gB n) = false ->
  kStop p c fuel (zA p c gA gB j) (zB p c gA gB j) j = n.
Proof.
  induction fuel as [|f IH]; intros j Hj Hf Ht Hn.
  - cbn [kStop]. lia.
  - rewrite kStop_S. destruct (Nat.eq_dec j n) as [->|Hne].
    + rewrite Hn. reflexivity.
    + rewrite (Ht j ltac:(lia)). rewrite <- zA_S, <- zB_S. apply IH; [lia | lia | intros i Hi; apply Ht; lia | exact Hn].
Qed.
End KS.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Lemma lev_p : S p = pk (S m0). Proof. destruct HL as (E & _). exact E. Qed.
Lemma lev_pa : Z.of_nat p = 46 * a + 12.
Proof. pose proof lev_p as E. cbn [pk] in E. unfold aL. lia. Qed.
Lemma lev_a4 : 3 * a + 1 = 4 ^ Z.of_nat (S m0).
Proof. pose proof (lin3k_phi.Lp_Z m0). unfold aL. lia. Qed.
Lemma lev_L4 : 3 * L + 1 = 4 ^ Z.of_nat (S p).
Proof. pose proof (lin3e17_law.LpN_Z p). unfold LN_. lia. Qed.
Lemma lev_am : 4 * Z.of_nat m0 + 1 <= a.
Proof. pose proof (lin3d16_epk.Lp_ge4 m0). unfold aL. lia. Qed.
Lemma lev_Lp : 16 * Z.of_nat p <= L.
Proof. pose proof lev_pa. pose proof lev_am. pose proof (LpN_16 p ltac:(lia)). unfold LN_. lia. Qed.
Theorem levC : cUA c = 24 * L /\ cUB c = 6 * L - 2 /\ cCA c = 9 * Z.of_nat p + 14 /\ cCB c = 9 * Z.of_nat p + 14 /\
  cTA c = 3 * Z.of_nat p + 4 /\ cTB c = 3 * Z.of_nat p + 4 /\ cKd c = 2 * L - 3 * Z.of_nat p /\
  WA p = 24 * L + 8 /\ WB p = 6 * L + 2.
Proof.
  destruct HN as (Hp & _ & _ & HC). pose proof lev_p as E.
  destruct (stats m0 p E) as (A & B & _). destruct (stats2 m0 p Hm E) as (A2 & B2 & _).
  unfold cstOK in HC. repeat (apply andb_prop in HC as [HC ?]).
  repeat match goal with Hx : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in Hx end.
  repeat match goal with Hx : _ = _ ?f |- _ => rewrite <- Hx; clear Hx end.
  rewrite (UoQ_k (S p) ltac:(lia)), (UoQ_k p Hp), !cAN13_k, !TN13_k, (KdF13_k p Hp), WA_k, WB_k, LN_S.
  unfold k1, k3. rewrite A, B, A2, B2. repeat split; lia.
Qed.
Theorem z_closed i : 15 * zA p c gA gB i = - (3312 + 5760 * a) * 16 ^ Z.of_nat i - 678 - 2310 * a /\
  zB p c gA gB i = - 228 - 770 * a - 6 * L - 4 * zA p c gA gB i.
Proof.
  destruct levC as (EUA & EUB & ECA & ECB & _ & _ & _ & EWA & EWB).
  destruct HL as (_ & EgB & EgA). unfold gBk, zAk in *.
  induction i as [|i [IH1 IH2]].
  - change (zA p c gA gB 0) with (gA - cUA c). change (zB p c gA gB 0) with (gB - cUB c).
    change (16 ^ Z.of_nat 0) with 1. lia.
  - rewrite zB_S, zA_S. unfold stA, stB. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite ECA, ECB, EWA, EWB. set (E := 16 ^ Z.of_nat i) in *. set (za := zA p c gA gB i) in *. set (zb := zB p c gA gB i) in *.
    clearbody E za zb. split; lia.
Qed.
Lemma z_even i : Z.even (zA p c gA gB i) = true /\ Z.even (zB p c gA gB i) = true.
Proof.
  assert (HA : Z.even (zA p c gA gB i) = true).
  { induction i as [|i IH].
    - destruct HL as (_ & _ & EgA). change (zA p c gA gB 0) with (gA - cUA c). rewrite EgA. unfold zAk.
      replace (-266 - 538 * a) with (2 * (-133 - 269 * a)) by lia. rewrite Z.even_mul. reflexivity.
    - destruct (z_closed i) as [E1 _]. destruct (z_closed (S i)) as [E2 _].
      rewrite Nat2Z.inj_succ, Z.pow_succ_r in E2 by lia.
      replace (zA p c gA gB (S i)) with (2 * (8 * zA p c gA gB i + 339 + 1155 * a)) by lia. rewrite Z.even_mul. reflexivity. }
  split; [exact HA|]. destruct (z_closed i) as [_ E2]. rewrite E2.
  replace (-228 - 770 * a - 6 * L - 4 * zA p c gA gB i) with (2 * (-114 - 385 * a - 3 * L - 2 * zA p c gA gB i)) by lia.
  rewrite Z.even_mul. reflexivity.
Qed.
Lemma pw_i i : (3 * a + 1) * 16 ^ Z.of_nat i = 4 ^ Z.of_nat (m0 + 1 + 2 * i).
Proof.
  rewrite lev_a4. replace (Z.of_nat (m0 + 1 + 2 * i)) with (Z.of_nat (S m0) + 2 * Z.of_nat i) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma step_true i : (2 * i + m0 + 5 <= p)%nat -> stepF p c (zA p c gA gB i) (zB p c gA gB i) = true.
Proof.
  intro Hi. destruct levC as (EUA & EUB & ECA & ECB & ETA & ETB & _ & EWA & EWB).
  unfold stepF. cbv zeta. rewrite <- zA_S, <- zB_S.
  destruct (z_closed i) as [A1 B1]. destruct (z_closed (S i)) as [A2 B2].
  destruct (z_even i) as [VA VB].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in A2 by lia.
  pose proof (pw_i i) as PW. pose proof lev_L4 as L4. pose proof lev_pa as Pa. pose proof lev_am as Am. pose proof lev_Lp as Lp16.
  assert (PB : 1024 * ((3 * a + 1) * 16 ^ Z.of_nat i) <= 3 * L + 1).
  { rewrite PW, L4. change 1024 with (4 ^ 5). rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  assert (E1 : 1 <= 16 ^ Z.of_nat i) by (apply (Z.pow_le_mono_r 16 0); lia).
  assert (AE : a <= a * 16 ^ Z.of_nat i) by nia.
  unfold mok. rewrite VA, VB, EUA, EUB, ECA, ECB, ETA, ETB, EWA, EWB.
  set (E := 16 ^ Z.of_nat i) in *. set (ae := a * E) in *.
  set (za := zA p c gA gB i) in *. set (zb := zB p c gA gB i) in *. set (za' := zA p c gA gB (S i)) in *. set (zb' := zB p c gA gB (S i)) in *.
  replace ((3 * a + 1) * E) with (3 * ae + E) in PB by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * (16 * E)) with (- 52992 * E - 92160 * ae) in A2 by (unfold ae; ring).
  clearbody E ae za zb za' zb'. clear PW VA VB.
  repeat (apply andb_true_intro; split); try reflexivity; apply Z.leb_le; lia.
Qed.
Lemma step_false i : (p <= 2 * i + m0 + 4)%nat -> stepF p c (zA p c gA gB i) (zB p c gA gB i) = false.
Proof.
  intro Hi. destruct levC as (EUA & EUB & ECA & ECB & ETA & ETB & _ & EWA & EWB).
  destruct (stepF p c (zA p c gA gB i) (zB p c gA gB i)) eqn:HS; [|reflexivity]. exfalso.
  unfold stepF in HS. cbv zeta in HS. repeat (apply andb_prop in HS as [HS ?]).
  match goal with Hx : mok (cUB c) _ _ _ = true |- _ => apply mok_ok in Hx; destruct Hx as (HB & _) end.
  destruct (z_closed i) as [A1 B1].
  pose proof (pw_i i) as PW. pose proof lev_L4 as L4. pose proof lev_pa as Pa. pose proof lev_am as Am. pose proof lev_a4 as A4.
  assert (PB : 3 * L + 1 <= 256 * ((3 * a + 1) * 16 ^ Z.of_nat i)).
  { rewrite PW, L4. change 256 with (4 ^ 4). rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  assert (EA : a <= 16 ^ Z.of_nat i).
  { replace 16 with (4 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia.
    assert (4 ^ Z.of_nat (S m0) <= 4 ^ (2 * Z.of_nat i)) by (apply Z.pow_le_mono_r; lia). lia. }
  rewrite ETB in HB.
  set (E := 16 ^ Z.of_nat i) in *. set (ae := a * E) in *.
  replace ((3 * a + 1) * E) with (3 * ae + E) in PB by (unfold ae; ring).
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * ae) in A1 by (unfold ae; ring).
  set (za := zA p c gA gB i) in *. set (zb := zB p c gA gB i) in *.
  clearbody E ae za zb. lia.
Qed.
Theorem kOf_val : kOf l = ((p - m0 - 5) / 2 + 1)%nat.
Proof.
  pose proof lev_pa as Pa. pose proof lev_am as Am.
  unfold kOf, kStopF. change (gA - cUA c) with (zA p c gA gB 0). change (gB - cUB c) with (zB p c gA gB 0).
  set (n := ((p - m0 - 5) / 2 + 1)%nat).
  assert (Hn : (2 * n + m0 + 3 <= p /\ p <= 2 * n + m0 + 4)%nat).
  { unfold n. pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. pose proof (Nat.mod_upper_bound (p - m0 - 5) 2 ltac:(lia)). lia. }
  apply kStop_val; try lia.
  - intros i Hi. apply step_true. lia.
  - apply step_false. lia.
Qed.
End Real.
#[local] Unset Default Proof Using.
