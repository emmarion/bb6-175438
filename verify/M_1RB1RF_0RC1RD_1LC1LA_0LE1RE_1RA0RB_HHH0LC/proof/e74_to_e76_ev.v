(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c3_to_d16_seeds d27_to_d36_late e22_to_e57_ev e25_to_e67_next e63_to_e72_lev.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e74_cyc.
Import lin3d16_seeds lin3e22_fam lin3e22_chk lin3e23_seq lin3e29_chain lin3e56_memo lin3e63_step lin3e65_const lin3e65_lock lin3e67_step lin3e67_lock
 lin3e69_lci lin3e69_seq lin3e69_stop lin3e69_size lin3e22_stop lin3e72_lev.
Lemma affL_le p c n : forall m a b, (m <= n)%nat -> affL p c n a b = true -> affL p c m a b = true.
Proof.
  induction n as [|n IH]; intros m a b Hm H.
  - replace m with O by lia. reflexivity.
  - destruct m as [|m]; [reflexivity|]. cbn [affL] in H |- *. cbv zeta in H |- *.
    apply andb_prop in H as [H1 H2]. rewrite H1. cbn [andb]. apply IH; [lia | exact H2].
Qed.
Lemma k1_488 : k1 488 = 488.
Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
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
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (4 ^ Z.of_nat (lp l)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation zAi := (zA (lp l) (lc l) (lgA l) (lgB l)).
Local Notation zBi := (zB (lp l) (lc l) (lgA l) (lgB l)).
Local Notation xq := (xqN (m0 + 2)).
Local Notation xz := (xZ (lp l) (lc l) (KfL (lp l)) (lgA l) (lgB l)).
Local Notation EV := (fun i : nat => EvEK (lp l) (xqN (m0 + 2) i)).
Lemma kap4 : Z.of_N (p4 (m0 + 2)) = 12 * a + 4.
Proof.
  rewrite lin3e29_chain.p4_Z. pose proof (lev_a4 m0 l Hm HN HL) as A4.
  replace (Z.of_nat (m0 + 2)) with (Z.succ (Z.of_nat (S m0))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma xs15 j : 15 * Z.of_N (xs (x0Kap (m0 + 2)) (DKap (m0 + 2)) j) = (828 + 1440 * a) * 16 ^ Z.of_nat j + 960 * a + 312.
Proof.
  pose proof (xs_closed (m0 + 2) j) as E. pose proof kap4 as K4.
  assert (EW : Z.of_N (16 ^ N.of_nat j) = 16 ^ Z.of_nat j) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (ED : Z.of_N (DKap (m0 + 2)) = 960 * a + 312) by (unfold DKap; lia).
  assert (EC : Z.of_N (cKap (m0 + 2)) = 828 + 1440 * a) by (unfold cKap; lia).
  apply (f_equal Z.of_N) in E. rewrite N2Z.inj_mul, N2Z.inj_add, N2Z.inj_mul, EW, ED, EC in E.
  change (Z.of_N 15) with 15 in E. rewrite E. ring.
Qed.
Lemma xq15 i : 15 * Z.of_N (xq i) = (13248 + 23040 * a) * 16 ^ Z.of_nat i + 960 * a + 312.
Proof. unfold xqN. rewrite (xs15 (S i)), Nat2Z.inj_succ, Z.pow_succ_r by lia. ring. Qed.
Lemma ccZ_val : ccZ p c K = - 552 * a - 160.
Proof.
  destruct (EvF_lv m0 l Hm HN HL) as [EE _]. destruct (levC m0 l Hm HN HL) as (EUA & _ & ECA & _ & _ & _ & _ & EWA & _).
  pose proof (lev_L4 m0 l Hm HN HL) as L4. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  unfold ccZ, gdZ. rewrite EE, EUA, ECA, EWA, <- L4. lia.
Qed.
Lemma xz15 i : 15 * xz i = (13248 + 23040 * a) * 16 ^ Z.of_nat i + 960 * a + 312.
Proof.
  rewrite xZ_eq, ccZ_val. destruct (z_closed m0 l Hm HN HL i) as [A1 _].
  set (E := 16 ^ Z.of_nat i) in *. set (za := zAi i) in *.
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * (a * E)) in A1 by ring.
  replace ((13248 + 23040 * a) * E) with (13248 * E + 23040 * (a * E)) by ring.
  set (ae := a * E) in *. clearbody E ae za. lia.
Qed.
Theorem orbit i : xz i = Z.of_N (xq i).
Proof. pose proof (xz15 i). pose proof (xq15 i). lia. Qed.
Lemma GZ_val i : GZ p c gA gB i = 6 * L + 4 * zAi i + 414 * a + 114.
Proof.
  destruct (levC m0 l Hm HN HL) as (EUA & _ & ECA & _ & _ & _ & _ & EWA & _).
  pose proof (lev_L4 m0 l Hm HN HL) as L4. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  unfold GZ, eAeZ, gdZ. rewrite EUA, ECA, EWA, <- L4. lia.
Qed.
Lemma k_le : (2 * k + m0 + 3 <= p)%nat.
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am. rewrite (kOf_val m0 l Hm HN HL).
  pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. lia.
Qed.
Lemma pb i : (i < k)%nat -> 1024 * ((3 * a + 1) * 16 ^ Z.of_nat i) <= 3 * L + 1.
Proof.
  intro Hi. pose proof k_le as KL. rewrite (pw_i m0 l Hm HN HL i), (lev_L4 m0 l Hm HN HL).
  change 1024 with (4 ^ 5). rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia.
Qed.
Lemma P4_L : 4 * P4 = 3 * L + 1.
Proof. pose proof (lev_L4 m0 l Hm HN HL) as L4. rewrite Nat2Z.inj_succ, Z.pow_succ_r in L4 by lia. lia. Qed.
Lemma P4_big : 1000000 <= P4.
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa.
  assert (4 ^ 10 <= P4) by (apply Z.pow_le_mono_r; lia). change (4 ^ 10) with 1048576 in *. lia.
Qed.
Lemma Q_P4 : Q = P4 * P4. Proof. apply pow4_sq. Qed.
Lemma Q_big : 1000000 * P4 <= Q.
Proof. rewrite Q_P4. pose proof P4_big. nia. Qed.
Lemma xz_bd i : (i < k)%nat -> 8000 <= xz i /\ xz i <= 3 * P4 /\ xz (S i) - xz i = (13248 + 23040 * a) * 16 ^ Z.of_nat i.
Proof.
  intro Hi. pose proof (xz15 i) as X1. pose proof (xz15 (S i)) as X2. pose proof (pb i Hi) as PB. pose proof P4_L as PL.
  pose proof (lev_am m0 l Hm HN HL) as Am.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in X2 by lia.
  assert (E1 : 1 <= 16 ^ Z.of_nat i) by (apply (Z.pow_le_mono_r 16 0); lia).
  set (E := 16 ^ Z.of_nat i) in *.
  replace ((13248 + 23040 * a) * (16 * E)) with (211968 * E + 368640 * (a * E)) in X2 by ring.
  replace ((13248 + 23040 * a) * E) with (13248 * E + 23040 * (a * E)) in * by ring.
  replace ((3 * a + 1) * E) with (3 * (a * E) + E) in PB by ring.
  assert (AE5 : 5 * E <= a * E) by (apply mul_ge5; lia).
  assert (AE1 : a <= a * E) by (apply mul_ge1; lia).
  set (ae := a * E) in *. set (x := xz i) in *. set (x' := xz (S i)) in *. clearbody E ae x x'. lia.
Qed.
Lemma EV15 i : 15 * EV i = 4096 * Q - 480 * (P4 * xz i) - 76.
Proof.
  cbv beta. change (EvEK p (xq i)) with (EvEOf p (xq i)). rewrite EvEOf_15, N2Z.inj_add, N2Z.inj_mul, lin3e29_chain.p4_Z, <- orbit.
  change (Z.of_N 2) with 2. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite Q_P4. ring.
Qed.
Lemma EV_bd i : (i < k)%nat -> 177 * Q - 6 <= EV i /\ EV i - EV (S i) = 32 * P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i).
Proof.
  intro Hi. destruct (xz_bd i Hi) as (X0 & X1 & X2). pose proof (EV15 i) as E1. pose proof (EV15 (S i)) as E2.
  pose proof Q_P4 as QP.
  assert (M : 0 <= P4 * xz i /\ P4 * xz i <= P4 * (3 * P4)) by (split; [apply Z.mul_nonneg_nonneg; lia | apply Z.mul_le_mono_nonneg_l; lia]).
  cbv beta in *. split.
  - replace (P4 * (3 * P4)) with (3 * Q) in M by (rewrite QP; ring).
    set (xp := P4 * xz i) in *. set (qq := Q) in *. set (ev := EvEK p (xq i)) in *. clearbody xp qq ev. lia.
  - assert (E3 : P4 * xz (S i) = P4 * xz i + P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i)) by (rewrite <- X2; ring).
    rewrite E3 in E2. replace (32 * P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i)) with (32 * (P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i))) by ring.
    set (xp := P4 * xz i) in *. set (d := P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i)) in *. set (qq := Q) in *.
    set (ev := EvEK p (xq i)) in *. set (ev' := EvEK p (xq (S i))) in *. clearbody xp d qq ev ev'. lia.
Qed.
Lemma gbc : Z.of_N (gBv K) + Z.of_N (cOvv K) = 2 * Z.of_nat p + 8.
Proof.
  pose proof (lev_p m0 l Hm HN HL) as E.
  assert (K1 : k1 (2 * p + 4) = 2 * Z.of_nat p + 4).
  { destruct (Nat.eq_dec m0 1) as [->|Hne].
    - cbn [pk] in E. replace p with 242%nat by (cbn in E; lia). exact k1_488.
    - destruct (statsE m0 p ltac:(lia) E) as (_ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. }
  unfold KfL. cbn [gBv cOvv]. rewrite nat_N_Z.
  replace (2 * p + 4)%nat with (S (2 * p + 3)) by lia. rewrite cells0_k, cOv_k.
  replace (S (2 * p + 3)) with (2 * p + 4)%nat by lia. rewrite K1. lia.
Qed.
Lemma gK_val x g : gK p K x g = Z.of_N g - EvEK p x - 6 * Z.of_nat p - 20.
Proof. pose proof gbc as G. unfold gK. lia. Qed.
Lemma aK_val x G : aK p K x G = EvEK p x + Z.of_N G + 2 * L + 3 * Z.of_nat p + 20.
Proof.
  destruct (EvF_lv m0 l Hm HN HL) as [_ Ecw]. destruct HN as (Hp & _). pose proof (qKv_k p Hp) as Eq.
  unfold aK. rewrite Ecw. lia.
Qed.
Definition Good (i : nat) (Fb : N) : Prop := (4100 <= Fb)%N /\ EV i + 6 * Z.of_nat p + 20 <= Z.of_N Fb.
Lemma zA_bd i : (i < k)%nat -> zAi i <= - 538 * a - 266 /\ 0 <= 5 * L + 4 * zAi i /\ zAi (S i) = 16 * zAi i + 678 + 2310 * a /\ 0 <= 7 * L + zAi (S i).
Proof.
  intro Hi. destruct (z_closed m0 l Hm HN HL i) as [A1 _]. destruct (z_closed m0 l Hm HN HL (S i)) as [A2 _].
  pose proof (pb i Hi) as PB. pose proof (lev_am m0 l Hm HN HL) as Am.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in A2 by lia.
  assert (E1 : 1 <= 16 ^ Z.of_nat i) by (apply (Z.pow_le_mono_r 16 0); lia).
  set (E := 16 ^ Z.of_nat i) in *.
  replace (- (3312 + 5760 * a) * (16 * E)) with (- 52992 * E - 92160 * (a * E)) in A2 by ring.
  replace (- (3312 + 5760 * a) * E) with (- 3312 * E - 5760 * (a * E)) in A1 by ring.
  replace ((3 * a + 1) * E) with (3 * (a * E) + E) in PB by ring.
  assert (AE5 : 5 * E <= a * E) by (apply mul_ge5; lia).
  assert (AE1 : a <= a * E) by (apply mul_ge1; lia).
  set (ae := a * E) in *. set (za := zAi i) in *. set (za' := zAi (S i)) in *. clearbody E ae za za'. lia.
Qed.
Lemma FbZ_val i : (i < k)%nat -> FbZ p c K kap gA gB i = EV i - 24 * L - 12 * zAi i - 1976 * a - 588.
Proof.
  intro Hi. destruct (levC m0 l Hm HN HL) as (EUA & EUB & ECA & ECB & _ & _ & EKd & EWA & EWB).
  destruct (z_closed m0 l Hm HN HL i) as [_ B1]. destruct (zA_bd i Hi) as (Z1 & Z2 & _).
  pose proof (GZ_val i) as EG. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  unfold FbZ, eBeZ, n3Z. rewrite aK_val, Z2N.id by (rewrite EG; lia). rewrite EG, B1, EKd, EWB, ECB. cbv beta. lia.
Qed.
Lemma good_S i : (i < k)%nat -> Good (S i) (Z.to_N (FbZ p c K kap gA gB i)).
Proof.
  intro Hi. unfold Good. cbv beta. rewrite (FbZ_val i Hi). destruct (EV_bd i Hi) as [EB ED]. destruct (zA_bd i Hi) as (Z1 & Z2 & _).
  pose proof Q_big as QG. pose proof P4_L as PL. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  assert (M : P4 * 13248 <= P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i)).
  { apply Z.mul_le_mono_nonneg_l; [lia|]. assert (0 <= a * 16 ^ Z.of_nat i) by (apply Z.mul_nonneg_nonneg; lia).
    replace ((13248 + 23040 * a) * 16 ^ Z.of_nat i) with (13248 * 16 ^ Z.of_nat i + 23040 * (a * 16 ^ Z.of_nat i)) by ring. lia. }
  replace (32 * P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i)) with (32 * (P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i))) in ED by ring.
  cbv beta in *.
  set (d := P4 * ((13248 + 23040 * a) * 16 ^ Z.of_nat i)) in *. set (ev := EvEK p (xq i)) in *. set (ev' := EvEK p (xq (S i))) in *.
  set (qq := Q) in *. set (pp := P4) in *. set (za := zAi i) in *. clearbody d ev ev' qq pp za.
  split; [|rewrite Z2N.id]; lia.
Qed.
Section NA.
Hypothesis HNA : lNA l <= WB p.
Lemma spC_ok i Fb : (i < k)%nat -> Good i Fb ->
  spC p c K gA gB (lNA l) 0 i (zAi i) (zBi i) (xq i) Fb = true.
Proof.
  intros Hi [HF1 HF2]. destruct (levC m0 l Hm HN HL) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd & EWA & EWB).
  destruct (z_closed m0 l Hm HN HL i) as [_ B1]. destruct (zA_bd i Hi) as (Z1 & Z2 & Z3 & Z4).
  destruct (z_even m0 l Hm HN HL i) as [VA VB].
  destruct (z_closed m0 l Hm HN HL 0) as [A0 B0]. destruct (z_closed m0 l Hm HN HL 1) as [A01 _].
  change (16 ^ Z.of_nat 0) with 1 in A0. change (16 ^ Z.of_nat 1) with 16 in A01.
  pose proof (GZ_val i) as EG. pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  destruct (EV_bd i Hi) as [EB _].
  pose proof P4_big as PG. pose proof Q_big as QG. pose proof P4_L as PL. pose proof (lev_L4 m0 l Hm HN HL) as L4.
  pose proof (orbit i) as EO. unfold xZ in EO.
  unfold spC. cbv zeta.
  change (cUA c + (4 * zAi i + (gdZ p - WA p) + cCA c)) with (GZ p c gA gB i) in *.
  assert (EX : (EvF K - (GZ p c gA gB i - 2) =? Z.of_N (xq i + 2 * p4 (S p))) = true).
  { apply Z.eqb_eq. rewrite N2Z.inj_add, N2Z.inj_mul, lin3e29_chain.p4_Z. change (Z.of_N 2) with 2. (clear - EO; lia). }
  rewrite EX, aK_val, gK_val, Z2N.id by (rewrite EG; lia).
  unfold mok, gdZ. rewrite VA, VB, EG, B1, EUA, EUB, ECA, ECB, ETA, ETB, EKd, EWA, EWB, <- L4. cbv beta in *.
  assert (EN : (0 <=? (if Nat.eqb i 0 then EvEK p (xq i) + (6 * L + 4 * zAi i + 414 * a + 114) + 2 * L + 3 * Z.of_nat p + 20 - 2
                       else 24 * L + 8 - (9 * Z.of_nat p + 14) - 3 * zAi 1)) = true).
  { apply Z.leb_le. destruct (Nat.eqb i 0); set (ev := EvEK p (xq i)) in *; set (qq := Q) in *; set (pp := P4) in *;
      set (za := zAi i) in *; set (za1 := zAi 1) in *; set (za0 := zAi 0) in *; clearbody ev qq pp za za1 za0; lia. }
  rewrite EN.
  set (ev := EvEK p (xq i)) in *. set (qq := Q) in *. set (pp := P4) in *. set (za := zAi i) in *.
  set (za1 := zAi 1) in *. set (za0 := zAi 0) in *. set (zb0 := zBi 0) in *. set (na := lNA l) in *.
  clearbody ev qq pp za za1 za0 zb0 na. clear EX EN EO.
  repeat (apply andb_true_intro; split); try reflexivity; first [apply Z.leb_le | apply N.leb_le]; (first [clear - A0 A01 Am B0 EB EWB HF1 HF2 HNA Hm PG PL Pa QG Z1 Z3 Z4; lia | clear - A01 Am Hm Pa Z1; lia | clear - A01 PG PL Z1 Z3 Z4; lia | clear - A01 PG PL Pa Z1 Z3 Z4; lia | clear - HF1; lia | clear - HF2; lia | clear - A01 EB PG PL Pa QG Z1 Z3 Z4; lia | clear - A0 PG PL Pa Z3 Z4; lia | clear - A0 Am Hm Z1; lia | clear - A0 EB PG PL Pa QG Z1; lia | clear - A01 EB PG PL Pa QG Z1; lia | clear - A0 A01 B0 EWB HNA PG PL Pa Z1 Z3 Z4; lia | clear - A0 A01 B0 PG PL Pa Z1 Z3 Z4; lia | lia]).
Qed.
Local Opaque Z.of_nat N.of_nat Z.to_N Z.of_N.
Lemma spL_ok_real n : forall i Fb, (i + n <= k)%nat -> Good i Fb ->
  spL p c K kap gA gB (lNA l) 0 n i (zAi i) (zBi i) (xq i) Fb = true.
Proof.
  induction n as [|n IH]; intros i Fb Hi HG; [reflexivity|].
  cbn [spL]. rewrite (spC_ok i Fb ltac:(lia) HG). cbn [andb].
  rewrite <- zA_S, <- zB_S.
  change (16 * xq i - DKap (m0 + 2))%N with (xq (S i)).
  change (Z.to_N (4 * zBi i + ((aK p K (xq i) (Z.to_N (cUA c + (4 * zAi i + (gdZ p - WA p) + cCA c))) - 2) - WB p) + cCB c - cKd c))
    with (Z.to_N (FbZ p c K kap gA gB i)).
  apply IH; [lia|]. apply good_S. lia.
Qed.
Local Transparent Z.of_nat N.of_nat Z.to_N Z.of_N.
Theorem body_from k0 n Fb0 : (k0 + n <= k)%nat -> Good k0 Fb0 -> lin3e23_seq.bodyB p c K kap gA gB (lNA l) 0 k0 n Fb0 = true.
Proof.
  intros Hk HG. unfold lin3e23_seq.bodyB. apply andb_true_intro. split.
  - apply (affL_le p c k); [lia|]. apply kStop_affL.
  - apply spL_ok_real; [lia | exact HG].
Qed.
Theorem body_real Fb0 : Good 0 Fb0 -> lin3e23_seq.bodyB p c K kap gA gB (lNA l) 0 0 k Fb0 = true.
Proof. apply body_from. lia. Qed.
End NA.
End Real.
End lin3e74_cyc.

Module lin3e76_ev.
Import lin3e22_chk lin3e23_seq lin3e56_memo lin3e74_cyc.
Definition goodb (m0 : nat) (l : Lv) (Fb : N) : bool :=
  ((4100 <=? Fb)%N && (EvEK (lp l) (xqN (m0 + 2) 0) + 6 * Z.of_nat (lp l) + 20 <=? Z.of_N Fb))%bool.
Lemma goodb_ok m0 l Fb : goodb m0 l Fb = true -> Good m0 l 0 Fb.
Proof. unfold goodb, Good. intro H. apply andb_prop in H as [H1 H2]. split; [apply N.leb_le, H1 | apply Z.leb_le, H2]. Qed.
End lin3e76_ev.
