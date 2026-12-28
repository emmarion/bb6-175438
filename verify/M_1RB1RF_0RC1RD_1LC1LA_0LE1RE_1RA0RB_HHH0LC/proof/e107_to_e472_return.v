(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk e111_conv_to_int e17_to_e54_endl e22_to_e57_ev e51_to_e107_sweep e52_to_e52_e2 e74_to_e96_ind
 e93_to_e191_boundary.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e107_skel.
Import lin3b1_jump lin3e51_wakef lin3e51_vbf lin3e93_sweep lin3e105_skel lin3e107_sweep.
Definition kfrzX (K : skel) : option skel :=
  let '(k, hl, q, bp) := K in
  match k with
  | KE => kfrz (k, hl, q, bp)
  | K1 => if bp =? 3 then Some (K1, flipH hl, (if Nat.eqb hl 1 then S q else q), 0) else None
  | KV => if bp =? 1 then Some (KE, flipH hl, (if Nat.eqb hl 1 then q else q - 1), 5) else None
  end.
Lemma p4_m4 q : 1 <= q -> exists e, p4 q = (4 * e)%Z.
Proof. intro H. destruct q as [|q]; [lia|]. exists (p4 q). apply p4S'. Qed.
Theorem vfrzX_sk s p g2 s' K K' : vfrzX s p g2 = Some s' -> fits s K -> kfrzX K = Some K' -> fits s' K'.
Proof.
  destruct s as [[[k Hd] q] Iv], K as [[[k0 hl] q0] bp]. intros HV HF HK.
  destruct k.
  - destruct HF as (<- & HF). exact (vfrz_sk _ p g2 s' (KE, hl, q0, bp) K' HV (conj eq_refl HF) HK).
  - destruct HF as (<- & <- & <- & HB). unfold vfrzX in HV. cbv zeta in HV. cbn [kfrzX] in HK.
    pose proof (LpN_m4 p) as LM.
    destruct (bchk p g2 && Nat.eqb (bres Iv) 3)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [_ CO]. apply Nat.eqb_eq in CO.
    destruct (bp =? 3) eqn:EB; [|discriminate]. apply Some_inj in HK. subst K'.
    destruct Hd as [|hd [|hd2 Hd]]; cbv zeta in HV; ifs HV; apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
      (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); left; (split; [(clear;lia)|]);
      unfold bres in *; generalize dependent (p4 q); generalize dependent (LpN p); intros; (clear - CO LM;lia).
  - destruct HF as (<- & <- & <- & HB). unfold vfrzX in HV. cbv zeta in HV. cbn [kfrzX] in HK.
    pose proof (LpN_m4 (p - 1)) as LM.
    destruct (bchkV p g2 && Nat.eqb (bres Iv) 1)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [_ CO]. apply Nat.eqb_eq in CO.
    destruct (bp =? 1) eqn:EB; [|discriminate]. apply Some_inj in HK. subst K'.
    destruct Hd as [|hd [|hd2 Hd]]; cbv zeta in HV; ifs HV; bools;
      (assert (HQ : 1 <= q) by lia); destruct (p4_m4 q HQ) as [e Ee];
      apply Some_inj in HV; subst s'; unfold fits, bokP, flipH; cbn [length Nat.eqb];
      (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); right; right; (split; [reflexivity|]);
      unfold bres in *; rewrite Ee; generalize dependent (LpN (p - 1)); intros; (clear - CO;lia).
Qed.
End lin3e107_skel.

Module lin3e123_tg.
Import lin3e51_wakef lin3e93_sweep lin3e105_skel lin3e107_sweep lin3e107_skel lin3e111_conv lin3e111_marg.
Definition UU : Z := (2 ^ 32)%Z.
Lemma UU_pos : (0 < UU)%Z. Proof. reflexivity. Qed.
Lemma BQ_poly q : (BQ q <= 2048 * (Z.of_nat q + 2) ^ 4)%Z.
Proof.
  unfold BQ, mqZ, mdZ, mrZ, mfZ, mvnZ. cbv zeta. set (z := Z.of_nat q).
  replace ((z + 2) ^ 4)%Z with (z * z * z * z + 8 * (z * z * z) + 24 * (z * z) + 32 * z + 16)%Z by ring.
  ring_simplify. replace (z ^ 2)%Z with (z * z)%Z by ring. replace (z ^ 3)%Z with (z * z * z)%Z by ring. replace (z ^ 4)%Z with (z * z * z * z)%Z by ring.
  lia.
Qed.
Lemma BQ_nn q : (0 <= BQ q)%Z.
Proof. unfold BQ. cbv zeta. polys q. lia. Qed.
Lemma BQ_ge q : (64 * Z.of_nat q + 400 <= BQ q)%Z.
Proof. unfold BQ. cbv zeta. polys q. lia. Qed.
Lemma pow4_grow n : (64 <= n)%nat -> (2 ^ 43 * (Z.of_nat n + 2) ^ 4 <= 2 * p4 n)%Z.
Proof.
  induction 1 as [|n Hn IH].
  - vm_compute. discriminate.
  - rewrite p4S'. replace (Z.of_nat (S n) + 2)%Z with ((Z.of_nat n + 2) + 1)%Z by lia.
    set (z := (Z.of_nat n + 2)%Z) in *.
    assert (((z + 1) ^ 4 <= 4 * z ^ 4)%Z).
    { replace ((z + 1) ^ 4)%Z with (z * z * z * z + 4 * (z * z * z) + 6 * (z * z) + 4 * z + 1)%Z by ring.
      replace (z ^ 4)%Z with (z * z * z * z)%Z by ring.
      lia. }
    nia.
Qed.
Lemma BQ_UU q : 64 <= q -> (BQ q * UU <= 2 * p4 q)%Z.
Proof.
  intro H. pose proof (BQ_poly q) as B. pose proof (pow4_grow q H) as G. unfold UU.
  assert ((2048 * (Z.of_nat q + 2) ^ 4) * 2 ^ 32 = 2 ^ 43 * (Z.of_nat q + 2) ^ 4)%Z by (change (2 ^ 43)%Z with (2048 * 2 ^ 32)%Z; ring).
  assert (BQ q * 2 ^ 32 <= (2048 * (Z.of_nat q + 2) ^ 4) * 2 ^ 32)%Z by (apply Z.mul_le_mono_nonneg_r; [vm_compute; discriminate|exact B]).
  lia.
Qed.
Definition tst : Type := (skel * Z)%type.
Definition zlK (K : skel) : Z := let '(k, hl, q, bp) := K in if Nat.eqb hl 0 then (2 * p4 q)%Z else (4 * p4 q)%Z.
Definition qK (K : skel) : nat := let '(k, hl, q, bp) := K in q.
Definition fitsT (s : sst) (t : tst) : Prop := let '(K, c) := t in fits s K /\ exists m, Mg s m /\ (c * zl s <= UU * m)%Z.
Lemma zl_fits s K : fits s K -> zl s = zlK K.
Proof.
  destruct s as [[[k Hd] q] Iv], K as [[[k0 hl] q0] bp]. intros (<- & <- & <- & _). unfold zl, zlK. destruct Hd; reflexivity.
Qed.
Lemma zlK_ge K : (2 * p4 (qK K) <= zlK K)%Z.
Proof. destruct K as [[[k hl] q] bp]. unfold zlK, qK. pose proof (p4_pos q). destruct (Nat.eqb hl 0); lia. Qed.
Definition gB : Type := (nat * Z * Z)%type.
Definition inGZ (h : N) (g : gB) : Prop := let '(rho, glo, ghi) := g in rN h = rho /\ (glo <= Z.of_N h <= ghi)%Z.
Definition mkGc (k : kd) (bp q : nat) : Z :=
  match k with
  | KE => match bp with 0 | 1 | 2 | 4 => 0%Z | _ => BQ q end
  | K1 => match bp with 0 => 0%Z | 2 | 4 => 4%Z | _ => BQ q end
  | KV => match bp with 0 => 0%Z | _ => BQ q end
  end.
Lemma mkGc_ok k bp b q : bokP bp b -> (mkG k b q <= mkGc k bp q)%Z.
Proof.
  pose proof (BQ_ge q) as B. unfold bokP, mkG, mkGc. intro H.
  destruct k; destruct bp as [|[|[|[|[|[|bp]]]]]]; destruct b as [|[|[|[|b]]]]; cbn [Nat.eqb]; clear - H B;lia.
Qed.
Lemma kend_law k hl q bp o rho K' b : kend (k, hl, q, bp) o rho = Some K' -> bokP bp b -> endlaw k o b = true.
Proof.
  unfold kend, bokP, endlaw. intros HK HB.
  destruct k; destruct bp as [|[|[|[|[|[|bp]]]]]]; destruct b as [|[|[|[|b]]]]; destruct o; cbn in HK |- *; try reflexivity; try discriminate HK; exfalso; lia.
Qed.
Lemma kfrzX_law k hl q bp K' b : kfrzX (k, hl, q, bp) = Some K' -> bokP bp b -> frzlaw k b = true.
Proof.
  unfold kfrzX, kfrz, bokP, frzlaw. intros HK HB.
  destruct k; destruct bp as [|[|[|[|[|[|bp]]]]]]; destruct b as [|[|[|[|b]]]]; cbn in HK |- *; try reflexivity; try discriminate HK; exfalso; lia.
Qed.
Definition fzOK (p : nat) : Prop := fzcl p = 7 * p + 11.
Lemma p4_addZ a b : p4 (a + b) = (p4 a * p4 b)%Z.
Proof. rewrite !p4_eq, Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. Qed.
Definition ast : Type := (skel * Z * Z)%type.
Definition fitsA (s : sst) (t : ast) : Prop :=
  let '(K, ca, cb) := t in let '(k, Hd, q, Iv) := s in
  fits s K /\ k <> KV /\ exists hd a b, Hd = [hd] /\ hd <= 1 /\
    (a <= Iv + Z.of_nat hd * (4 * p4 q) <= 4 * p4 q - b)%Z /\ (ca * (4 * p4 q) <= UU * a)%Z /\ (cb * (4 * p4 q) <= UU * b)%Z.
Definition Amk (t : ast) (g : gB) (t' : ast) : Prop :=
  let '(K, ca, cb) := t in let '(K', ca', cb') := t' in let '(rho, glo, ghi) := g in let '(k, hl, q, bp) := K in
  64 <= q /\ (1 <= ca)%Z /\ (1 <= cb)%Z /\ K' = (k, hl, S q, rho) /\ (BQ q <= glo)%Z /\
  (UU * ghi <= (ca - ca') * (4 * p4 (S q)))%Z /\ ((cb' - cb) * (4 * p4 (S q)) <= UU * (glo - 28))%Z.
Lemma vmk_form k Hd q Iv h s' : k <> KV -> vmk (k, Hd, q, Iv) h = Some s' ->
  exists cc, (cc = 4 \/ cc = 28)%Z /\ s' = (k, Hd, S q, (4 * Iv + cc - Z.of_N h)%Z).
Proof.
  intros Hk HV. unfold vmk in HV. cbv zeta in HV.
  destruct k; [| |congruence]; (destruct (bres Iv) as [|[|[|b]]]); ifs HV; apply Some_inj in HV; subst s';
    first [exists 4%Z; split; [left; reflexivity|reflexivity] | exists 28%Z; split; [right; reflexivity|reflexivity]].
Qed.
Theorem Amk_ok s t g h t' : Amk t g t' -> fitsA s t -> inGZ h g -> exists s', vmk s h = Some s' /\ fitsA s' t'.
Proof.
  destruct t as [[K ca] cb], t' as [[K' ca'] cb'], g as [[rho glo] ghi]. destruct K as [[[k0 hl] q0] bp].
  destruct s as [[[k Hd] q] Iv]. intros (Hq & Hca & Hcb & -> & HG & HA & HB) (HF & Hk & hd & a & b & -> & Hhd & HE & Ha & Hb) [Hr Hh].
  pose proof HF as HF0. destruct HF as (<- & HL & <- & Hbp).
  pose proof (p4_pos q) as PP. pose proof UU_pos as UP. pose proof (BQ_UU q Hq) as BU.
  assert (Za : (BQ q <= a)%Z).
  { apply (Z.mul_le_mono_pos_l _ _ UU UP). assert (1 * (4 * p4 q) <= ca * (4 * p4 q))%Z by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  assert (Zb : (BQ q <= b)%Z).
  { apply (Z.mul_le_mono_pos_l _ _ UU UP). assert (1 * (4 * p4 q) <= cb * (4 * p4 q))%Z by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  assert (HM : Mg (k, [hd], q, Iv) (Z.min a b)) by (unfold Mg; split; [exact Hhd|lia]).
  assert (HG2 : (mkG k (bres Iv) q <= Z.of_N h)%Z).
  { pose proof (BQ_ge q) as BG. unfold mkG. destruct k; [| |congruence]; destruct (bres Iv) as [|[|[|[|x]]]]; cbn [Nat.eqb]; (clear - BG HG Hh Hq;lia). }
  destruct (vmk_mgR k [hd] q Iv h (Z.min a b) ltac:(lia) HM ltac:(lia) HG2)
    as (s' & E & _ & _).
  exists s'. split; [exact E|].
  destruct (vmk_form k [hd] q Iv h s' Hk E) as (cc & Hcc & ->).
  assert (HK : kmk (k, hl, q, bp) (rN h) = Some (k, hl, S q, rN h)) by (destruct k; [reflexivity|reflexivity|congruence]).
  pose proof (vmk_sk _ h _ _ _ E HF0 HK) as HF'. rewrite Hr in HF'.
  unfold fitsA. split; [exact HF'|]. split; [exact Hk|].
  exists hd, (4 * a + 4 - Z.of_N h)%Z, (4 * b - 28 + Z.of_N h)%Z. split; [reflexivity|]. split; [exact Hhd|].
  rewrite (p4S' q) in *. set (Zq := (4 * p4 q)%Z) in *.
  assert (A2 : (UU * Z.of_N h <= UU * ghi)%Z) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (B2 : (UU * (glo - 28) <= UU * (Z.of_N h - 28))%Z) by (apply Z.mul_le_mono_nonneg_l; lia).
  replace ((ca - ca') * (4 * Zq))%Z with (4 * (ca * Zq) - ca' * (4 * Zq))%Z in HA by ring.
  replace ((cb' - cb) * (4 * Zq))%Z with (cb' * (4 * Zq) - 4 * (cb * Zq))%Z in HB by ring.
  split; [(clear - HE Hcc Hq Zq;nia)|]. split.
  - replace (UU * (4 * a + 4 - Z.of_N h))%Z with (4 * (UU * a) + 4 * UU - UU * Z.of_N h)%Z by ring. lia.
  - replace (UU * (4 * b - 28 + Z.of_N h))%Z with (4 * (UU * b) + UU * (Z.of_N h - 28))%Z by ring. lia.
Qed.
Inductive Amks : ast -> list gB -> ast -> Prop :=
| Am_nil t : Amks t [] t
| Am_cons t g t1 r t' : Amk t g t1 -> Amks t1 r t' -> Amks t (g :: r) t'.
Theorem Amks_ok t gsA t' : Amks t gsA t' -> forall hs s, Forall2 inGZ hs gsA -> fitsA s t ->
  exists s', (forall tl, vtrain s (hs ++ tl) = vtrain s' tl) /\ fitsA s' t'.
Proof.
  induction 1 as [t|t g t1 r t' H1 HR IH]; intros hs s HI HS.
  - inversion HI; subst. exists s. split; [intro tl; reflexivity|exact HS].
  - inversion HI as [|h y hs' r' Hh HI']; subst. destruct (Amk_ok s t g h t1 H1 HS Hh) as (s1 & E1 & HS1).
    destruct (IH hs' s1 HI' HS1) as (s' & E & HS'). exists s'. split; [|exact HS']. intro tl. cbn [app vtrain]. rewrite E1. apply E.
Qed.
End lin3e123_tg.

Module lin3e472_return.
Import lin3r_rules lin3r_round lin3b1_jump lin3e84_seq lin3e91_sweep lin3e107_cfold lin3d24_leftend lin3e96_ind lin3e51_wakef lin3e136_fs lin3e23_body
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition frozen_tail q := fzB (q-1) ([S1] *> 0inf).
Lemma frozen_end q : exists X,lin3e25_body.Fin X /\ frozen_tail q=lin3c3_marker.mk6 *> X.
Proof.
 exists ([S1] *> rs (T1::fzr (q-1)) ([S1] *> 0inf)). split;[|reflexivity].
 apply lin3e25_body.Fin_app. rewrite rs_flat. apply lin3e25_body.Fin_app.
 apply (lin3e25_body.Fin_app [S1]). exact (lin3e25_body.Fin_den []).
Qed.
Definition return_from m q (a:N) :=
 lin3d38_level0.Barr0 (retS (map N.to_nat (pinchK m)) ([S0]^^(N.to_nat a) *> frozen_tail q)).
Lemma freeze_return m q I s obj len W G n :
 64<=q -> (12*Z.of_nat q+12<=I)%Z ->
 Rep s W G -> StepOKC s obj len (K1,[],q,I) ->
 exists a, (Z.of_N a=Z.of_nat (n+clS s W+N.to_nat G+len)+I-4*Z.of_nat q-6)%Z /\
 cfgS s W (Lpin m) n ([S0]^^(N.to_nat G) *> obj 0inf) -[tm]->+ return_from m q a.
Proof.
 intros Q H R Step.
 destruct (freeze_P_blank _ _ _ q I ltac:(lia) K1 ltac:(discriminate)
   Step ltac:(lia) W G R 0inf (map N.to_nat (pinchK m)++lin3d24_leftend.KA) n)
   as (X & Run & Eq).
 change (tlen (kT K1)) with 1 in Eq.
 destruct X as [|x];[lia|].
 exists (N.of_nat x). split;[lia|]. unfold return_from. rewrite Nat2N.id.
 pose proof (ret_run _ (repeat Tp (S x)) (frozen_tail q) (pinchK_ge2 m) eq_refl) as U.
 rewrite rs_tl0_rep in U. exact (progress_trans _ _ _ _ Run U).
Qed.
End lin3e472_return.
