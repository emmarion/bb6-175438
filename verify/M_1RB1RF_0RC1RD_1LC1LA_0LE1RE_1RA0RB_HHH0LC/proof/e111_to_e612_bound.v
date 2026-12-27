(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d31_to_e16_pi e105_to_e107_skel e48_to_e88_norm e51_to_e111_item e51_to_e93_frz m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e111_conv.
Import lin3e93_sweep.
Ltac props := repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ && _)%bool = false |- _ => apply andb_false_iff in H; destruct H
  | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _)%Z = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _)%Z = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _)%Z = false |- _ => apply Z.ltb_ge in H
  | H : (_ <=? _)%N = true |- _ => apply N.leb_le in H
  | H : (_ <=? _)%N = false |- _ => apply N.leb_gt in H
  end.
Ltac gifs := repeat match goal with
  | |- context [if ?c then _ else _] => let C := fresh "G" in destruct c eqn:C
  end.
Lemma p4_pos q : (0 < p4 q)%Z. Proof. rewrite p4_eq. apply Z.pow_pos_nonneg; lia. Qed.
End lin3e111_conv.

Module lin3e111_int.
Import lin3e51_vseg lin3e82_word lin3e93_sweep lin3e105_skel lin3e111_conv lin3e48_abse.
Lemma six_ge j : (6 <= Z.of_N (6 * lin3e0_fastphi.LpF j))%Z.
Proof. rewrite six_LZ. assert (0 < 4 ^ Z.of_nat j)%Z by (apply Z.pow_pos_nonneg; lia). lia. Qed.
Lemma six_res j : rN (6 * lin3e0_fastphi.LpF j) = 2.
Proof. unfold rN. rewrite six_mod. reflexivity. Qed.
Lemma hv_nn Hd : (0 <= hv Hd)%Z.
Proof. destruct Hd as [|h [|h2 Hd]]; cbn [hv]; lia. Qed.
Lemma absI_res2 q0 m : forall I, bres I = 2 -> bres (absI I (dsegN q0 m)) = 2.
Proof.
  induction m as [|m IH]; intros I HI; [exact HI|]. cbn [dsegN absI]. apply IH.
  pose proof (six_mod (q0 + m)) as HM. unfold bres in *. lia.
Qed.
Lemma absI_low Hd q0 m : forall I q, (-2 <= absI I (dsegN q0 m) + hv Hd * p4 (S (q + m)))%Z -> (-2 <= I + hv Hd * p4 (S q))%Z.
Proof.
  induction m as [|m IH]; intros I q H; [rewrite Nat.add_0_r in H; exact H|].
  cbn [dsegN absI] in H. replace (q + S m) with (S q + m) in H by lia.
  apply IH in H. pose proof (six_ge (q0 + m)) as H6. rewrite (p4S' (S q)) in H. pose proof (hv_nn Hd) as HN. pose proof (p4_pos (S q)) as HP.
  nia.
Qed.
Theorem train2 q0 m : forall k Hd q I, k <> KV -> bres I = 2 -> (0 <= lval Hd (q + m) (absIseg q0 m I))%Z ->
  vtrainD (k, Hd, q, I) q0 m = Some (k, Hd, q + m, absIseg q0 m I).
Proof.
  induction m as [|m IH]; intros k Hd q I Hk HB HL.
  - rewrite absIseg_eq. cbn [vtrainD dsegN absI]. rewrite Nat.add_0_r. reflexivity.
  - rewrite absIseg_eq in *. cbn [vtrainD]. cbn [dsegN absI] in *.
    set (h := (6 * lin3e0_fastphi.LpF (q0 + m))%N) in *.
    assert (HB1 : bres (4 * I + 4 - Z.of_N h) = 2). { pose proof (six_mod (q0 + m)) as HM. fold h in HM. unfold bres in *. lia. }
    assert (HL0 : (-2 <= I + hv Hd * p4 (S q))%Z).
    { apply (absI_low Hd q0 (S m) I q). cbn [dsegN absI]. fold h. unfold lval in HL. rewrite (absI_res2 q0 m _ HB1) in HL. lia. }
    assert (EV : vmk (k, Hd, q, I) h = Some (k, Hd, S q, (4 * I + 4 - Z.of_N h)%Z)).
    { unfold vmk. cbv zeta. unfold lval. rewrite HB. pose proof (six_ge (q0 + m)) as H6. fold h in H6.
      destruct k; [| |congruence]; cbv beta iota.
      - replace (0 <=? I + Z.of_nat 2 + hv Hd * p4 (S q))%Z with true by (symmetry; apply Z.leb_le; lia). reflexivity.
      - replace (0 <=? I + Z.of_nat 2 + hv Hd * p4 (S q))%Z with true by (symmetry; apply Z.leb_le; lia).
        replace (4 <=? Z.of_N h)%Z with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
    rewrite EV. replace (q + S m) with (S q + m) in * by lia. rewrite <- absIseg_eq in *. apply IH; assumption.
Qed.
End lin3e111_int.

Module lin3e111_marg.
Import lin3b1_jump lin3e51_wakef lin3e51_vbf lin3e82_word lin3e93_sweep lin3e105_skel lin3e107_sweep lin3e111_conv.
Definition Mg (s : sst) (m : Z) : Prop :=
  let '(k, Hd, q, Iv) := s in
  match Hd with
  | [] => (m <= Iv <= 2 * p4 q - m)%Z \/ (2 * p4 q + m <= Iv <= 4 * p4 q - m)%Z
  | [hd] => hd <= 1 /\ (m <= Iv + Z.of_nat hd * (4 * p4 q) <= 4 * p4 q - m)%Z
  | _ => False
  end.
Definition zl (s : sst) : Z := let '(k, Hd, q, Iv) := s in match Hd with [] => (2 * p4 q)%Z | _ => (4 * p4 q)%Z end.
Definition BQ (q : nat) : Z :=
  let z := Z.of_nat q in (8 * (mqZ z + mdZ z + mrZ z + mfZ z + mvnZ (2 * z) z + mvnZ (2 * z - 1) z) + 64 * z + 400)%Z.
Lemma mq_nn z : (0 <= z -> 0 <= mqZ z)%Z. Proof. unfold mqZ. nia. Qed.
Lemma md_nn z : (0 <= z -> 0 <= mdZ z)%Z. Proof. unfold mdZ. nia. Qed.
Lemma mr_nn z : (0 <= z -> 0 <= mrZ z)%Z. Proof. unfold mrZ. nia. Qed.
Lemma mf_nn z : (0 <= z -> 0 <= mfZ z)%Z. Proof. unfold mfZ. nia. Qed.
Lemma mvn_nn n z : (0 <= n -> 0 <= z -> 0 <= mvnZ n z)%Z.
Proof. intros Hn Hz. unfold mvnZ. assert (0 <= n * z)%Z by nia. assert (0 <= (n + 1) * (2 * n * z + 4 * (n + 1)))%Z by nia. nia. Qed.
Lemma mvn_nn1 z : (0 <= z -> 0 <= mvnZ (2 * z - 1) z)%Z.
Proof.
  intro Hz. assert (z = 0 \/ 1 <= z)%Z as [-> | H] by lia; [vm_compute; discriminate|]. apply mvn_nn; lia.
Qed.
Definition mkM (k : kd) (b : nat) (m h : Z) : Z :=
  if isV k then (if Nat.eqb b 1 then m / 2 - h - 4 else if Nat.eqb b 0 then 4 * m - h - 28 else m - h - 17)%Z else (4 * m - h - 28)%Z.
Definition mkR (k : kd) (b : nat) : Z := if isV k then (if Nat.eqb b 1 then 1 else if Nat.eqb b 0 then 8 else 2)%Z else 8%Z.
Ltac polys q :=
  pose proof (mq_nn (Z.of_nat q) ltac:(lia)); pose proof (md_nn (Z.of_nat q) ltac:(lia)); pose proof (mr_nn (Z.of_nat q) ltac:(lia));
  pose proof (mf_nn (Z.of_nat q) ltac:(lia)); pose proof (mvn_nn (2 * Z.of_nat q) (Z.of_nat q) ltac:(lia) ltac:(lia));
  pose proof (mvn_nn1 (Z.of_nat q) ltac:(lia)).
Ltac fin_mg := eexists; (split; [gifs; props; first [exfalso; unfold bres in *; lia | reflexivity]|]); unfold Mg, zl; cbv beta iota; unfold bres in *; lia.
Lemma p4_pred q : 1 <= q -> p4 q = (4 * p4 (q - 1))%Z.
Proof. intro H. destruct q as [|q]; [lia|]. replace (S q - 1) with q by lia. apply p4S'. Qed.
Definition mkG (k : kd) (b : nat) (q : nat) : Z :=
  match k with
  | KE => if Nat.eqb b 3 then BQ q else 0%Z
  | K1 => if Nat.eqb b 0 then 0%Z else if Nat.eqb b 2 then 4%Z else BQ q
  | KV => if Nat.eqb b 0 then 0%Z else BQ q
  end.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4.
Theorem vmk_mgR k Hd q Iv h m : 2 <= q -> Mg (k, Hd, q, Iv) m -> (BQ q <= m)%Z -> (mkG k (bres Iv) q <= Z.of_N h)%Z ->
  exists s', vmk (k, Hd, q, Iv) h = Some s' /\ (Mg s' (mkM k (bres Iv) m (Z.of_N h)) /\ 2 * zl s' = mkR k (bres Iv) * zl (k, Hd, q, Iv))%Z.
Proof.
  intros Hq HM Hm Hh. unfold BQ in *. cbv zeta in *. polys q.
  pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP. pose proof (p4_pred q ltac:(lia)) as PM. pose proof (p4_pos (q - 1)) as PP1.
  pose proof (bres_lt Iv) as BL. unfold vmk. cbv zeta. unfold lval, mkM, mkR.
  destruct Hd as [|hd [|hd2 Hd]]; cbn [Mg] in HM; [| |contradiction].
  - cbn [hv]. destruct HM as [HM|HM];
      (destruct k; cbn [isV]; (destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia]); cbn [Nat.eqb]; cbn [mkG Nat.eqb] in Hh; unfold BQ in Hh; cbv zeta in Hh; fin_mg).
  - destruct HM as [Hhd HM]. cbn [hv].
    destruct hd as [|[|hd]]; [| |lia];
      (destruct k; cbn [isV]; (destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia]); cbn [Nat.eqb]; cbn [mkG Nat.eqb] in Hh; unfold BQ in Hh; cbv zeta in Hh; fin_mg).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4.
Definition endlaw (k : kd) (o : bool) (b : nat) : bool :=
  match k with KE => Nat.ltb b 3 | K1 => Nat.even b | KV => if o then negb (Nat.eqb b 0) else Nat.leb 2 b end.
Definition endM (k : kd) (o : bool) (b : nat) (m g : Z) : Z :=
  match k with
  | KE => if o then 64 * m - g - 256 else 16 * m - g - 256
  | K1 => if o then 32 * m - g - 256 else 64 * m - g - 256
  | KV => if o then (if Nat.eqb b 1 then 4 * m - g - 256 else 16 * m - g - 256) else 4 * m - g - 256
  end%Z.
Definition endR (k : kd) (o : bool) (b : nat) : Z :=
  match k with KE => if o then 128 else 32 | K1 => if o then 64 else 128 | KV => if o then (if Nat.eqb b 1 then 8 else 32) else 8 end%Z.
Ltac fin_mg2 := eexists; (split; [gifs; props; first [exfalso; unfold bres in *; lia | reflexivity]|]);
  unfold Mg, zl; cbv beta iota; cbn [Nat.add]; unfold bres in *; lia.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4.
Theorem vend_mg k Hd q Iv o g m : 2 <= q -> Mg (k, Hd, q, Iv) m -> (BQ q <= m)%Z -> (BQ q <= Z.of_N g)%Z ->
  endlaw k o (bres Iv) = true ->
  exists s', vend (k, Hd, q, Iv) o g = Some s' /\ (Mg s' (endM k o (bres Iv) m (Z.of_N g)) /\ 2 * zl s' = endR k o (bres Iv) * zl (k, Hd, q, Iv))%Z.
Proof.
  intros Hq HM Hm Hh HL. unfold BQ in *. cbv zeta in *. polys q.
  pose proof (p4S' q) as PS. pose proof (p4S' (S q)) as PS2. pose proof (p4S' (S (S q))) as PS3. pose proof (p4_pos q) as PP.
  pose proof (bres_lt Iv) as BL. unfold vend. cbv zeta. unfold lval, endM, endR.
  destruct Hd as [|hd [|hd2 Hd]]; cbn [Mg] in HM; [| |contradiction].
  - cbn [hv]. destruct HM as [HM|HM];
      (destruct k, o; (destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia]); cbn in HL; try discriminate HL;
       cbn [Nat.even Nat.ltb Nat.leb Nat.eqb andb]; fin_mg2).
  - destruct HM as [Hhd HM]. cbn [hv].
    destruct hd as [|[|hd]]; [| |lia];
      (destruct k, o; (destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia]); cbn in HL; try discriminate HL;
       cbn [Nat.even Nat.ltb Nat.leb Nat.eqb andb]; fin_mg2).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4.
Definition frzlaw (k : kd) (b : nat) : bool := match k with KE => Nat.odd b | K1 => Nat.eqb b 3 | KV => Nat.eqb b 1 end.
Definition frzroom (k : kd) (p : nat) : Z := Z.of_N (6 * LpN (if isV k then p - 1 else p)).
Definition frzM (k : kd) (m room : Z) : Z := if isV k then (m / 2 - room - 4)%Z else (2 * m - room - 40)%Z.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4.
Theorem vfrzX_mg k Hd q Iv p g2 m : 2 <= q -> Mg (k, Hd, q, Iv) m -> (BQ q <= m)%Z -> (BQ q <= frzroom k p)%Z ->
  (if isV k then bchkV p g2 else bchk p g2) = true -> frzlaw k (bres Iv) = true ->
  exists s', vfrzX (k, Hd, q, Iv) p g2 = Some s' /\ (Mg s' (frzM k m (frzroom k p)) /\ 2 * zl s' = (if isV k then 1 else 4) * zl (k, Hd, q, Iv))%Z.
Proof.
  intros Hq HM Hm Hh HB HL. unfold BQ in *. cbv zeta in *. polys q.
  pose proof (p4S' q) as PS. pose proof (p4_pos q) as PP. pose proof (p4_pred q ltac:(lia)) as PM. pose proof (p4_pos (q - 1)) as PP1.
  pose proof (bres_lt Iv) as BL. unfold vfrzX, vfrz. cbv zeta. unfold lval, frzM. unfold frzroom in *.
  destruct k; cbn [isV] in *; rewrite HB; cbn [andb];
    [generalize dependent (Z.of_N (6 * LpN p)) | generalize dependent (Z.of_N (6 * LpN p)) | generalize dependent (Z.of_N (6 * LpN (p - 1)))];
    intros room Hh;
    (destruct Hd as [|hd [|hd2 Hd]]; cbn [Mg] in HM; [| |contradiction]);
    [ cbn [hv]; destruct HM as [HM|HM] | destruct HM as [Hhd HM]; cbn [hv]; (destruct hd as [|[|hd]]; [| |lia])
    | cbn [hv]; destruct HM as [HM|HM] | destruct HM as [Hhd HM]; cbn [hv]; (destruct hd as [|[|hd]]; [| |lia])
    | cbn [hv]; destruct HM as [HM|HM] | destruct HM as [Hhd HM]; cbn [hv]; (destruct hd as [|[|hd]]; [| |lia]) ];
    ((destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia]); cbn in HL; try discriminate HL; cbn [Nat.odd Nat.even Nat.eqb negb andb]; fin_mg2).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4.
Lemma zl_pos s : (0 < zl s)%Z.
Proof. destruct s as [[[k Hd] q] Iv]. unfold zl. pose proof (p4_pos q). destruct Hd; lia. Qed.
End lin3e111_marg.

Module lin3e123_tg.
Import lin3e51_wakef lin3e51_vbf lin3e51_sweepv lin3e51_vseg lin3e82_word lin3e93_sweep lin3e105_skel lin3e107_sweep lin3e107_skel lin3e111_conv
 lin3e111_int lin3e111_marg lin3e111_item lin3e48_abse.
Definition UU : Z := (2 ^ 32)%Z.
Lemma UU_pos : (0 < UU)%Z. Proof. reflexivity. Qed.
Lemma BQ_poly q : (BQ q <= 2048 * (Z.of_nat q + 2) ^ 4)%Z.
Proof.
  unfold BQ, mqZ, mdZ, mrZ, mfZ, mvnZ. cbv zeta. set (z := Z.of_nat q). assert (Hz : (0 <= z)%Z) by lia.
  assert (H2 : (0 <= z * z)%Z) by nia. assert (H3 : (0 <= z * z * z)%Z) by nia. assert (H4 : (0 <= z * z * z * z)%Z) by nia.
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
    set (z := (Z.of_nat n + 2)%Z) in *. assert (Hz : (66 <= z)%Z) by lia.
    assert (((z + 1) ^ 4 <= 4 * z ^ 4)%Z).
    { replace ((z + 1) ^ 4)%Z with (z * z * z * z + 4 * (z * z * z) + 6 * (z * z) + 4 * z + 1)%Z by ring.
      replace (z ^ 4)%Z with (z * z * z * z)%Z by ring.
      assert (H2 : (66 * z <= z * z)%Z) by nia. assert (H3 : (66 * (z * z) <= z * z * z)%Z) by nia. assert (H4 : (66 * (z * z * z) <= z * z * z * z)%Z) by nia.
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
Lemma marg_BQ s K c m : fits s K -> 64 <= qK K -> (1 <= c)%Z -> (c * zl s <= UU * m)%Z -> (BQ (qK K) <= m)%Z.
Proof.
  intros HF Hq Hc Hm. rewrite (zl_fits s K HF) in Hm. pose proof (zlK_ge K) as Z1. pose proof (BQ_UU (qK K) Hq) as B. pose proof UU_pos as UP. pose proof (p4_pos (qK K)) as PP.
  assert (1 * zlK K <= c * zlK K)%Z by (apply Z.mul_le_mono_nonneg_r; lia).
  apply (Z.mul_le_mono_pos_l _ _ UU UP). lia.
Qed.
Lemma marg_step (c c' Zl Zl' R m m' h a : Z) : (0 <= R)%Z -> (2 * Zl' = R * Zl)%Z -> (c * Zl <= UU * m)%Z ->
  (R * m <= 2 * m' + 2 * h + 2 * a)%Z -> (UU * (h + a) <= (c - c') * Zl')%Z -> (c' * Zl' <= UU * m')%Z.
Proof.
  intros HR HZ Hc Hm Hd. pose proof UU_pos as UP.
  assert (A1 : (R * (c * Zl) <= R * (UU * m))%Z) by (apply Z.mul_le_mono_nonneg_l; assumption).
  assert (A2 : (UU * (R * m) <= UU * (2 * m' + 2 * h + 2 * a))%Z) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (A3 : (R * (c * Zl) = 2 * (c * Zl'))%Z) by (replace (R * (c * Zl))%Z with (c * (R * Zl))%Z by ring; rewrite <- HZ; ring).
  assert (A4 : (R * (UU * m) = UU * (R * m))%Z) by ring.
  replace ((c - c') * Zl')%Z with (c * Zl' - c' * Zl')%Z in Hd by ring.
  replace (UU * (2 * m' + 2 * h + 2 * a))%Z with (2 * (UU * m') + 2 * (UU * (h + a)))%Z in A2 by ring. lia.
Qed.
Definition gB : Type := (nat * Z * Z)%type.
Definition inGZ (h : N) (g : gB) : Prop := let '(rho, glo, ghi) := g in rN h = rho /\ (glo <= Z.of_N h <= ghi)%Z.
Definition subGZ (g : gB) (bn : N) : gB :=
  let '(rho, glo, ghi) := g in (N.to_nat ((N.of_nat rho + 4 - bn mod 4) mod 4), glo - Z.of_N bn, ghi - Z.of_N bn)%Z.
Lemma subGZ_ok h g bn : inGZ h g -> (Z.of_N bn <= (let '(_, glo, _) := g in glo))%Z -> inGZ (h - bn) (subGZ g bn).
Proof. destruct g as [[rho glo] ghi]. unfold subGZ, inGZ, rN. intros [E H] HS. split; lia. Qed.
Definition mkGc (k : kd) (bp q : nat) : Z :=
  match k with
  | KE => match bp with 0 | 1 | 2 | 4 => 0%Z | _ => BQ q end
  | K1 => match bp with 0 => 0%Z | 2 | 4 => 4%Z | _ => BQ q end
  | KV => match bp with 0 => 0%Z | _ => BQ q end
  end.
Lemma mkGc_ok k bp b q : bokP bp b -> (mkG k b q <= mkGc k bp q)%Z.
Proof.
  pose proof (BQ_ge q) as B. unfold bokP, mkG, mkGc. intro H.
  destruct k; destruct bp as [|[|[|[|[|[|bp]]]]]]; destruct b as [|[|[|[|b]]]]; cbn [Nat.eqb]; lia.
Qed.
Lemma mkM_le k b m h : (mkR k b * m <= 2 * mkM k b m h + 2 * h + 2 * 28)%Z.
Proof. unfold mkR, mkM. destruct k; cbn [isV]; try lia. destruct (Nat.eqb b 1); [lia|]. destruct (Nat.eqb b 0); lia. Qed.
Lemma mkR_nn k b : (0 <= mkR k b)%Z.
Proof. unfold mkR. destruct k; cbn [isV]; try lia. destruct (Nat.eqb b 1); [lia|]. destruct (Nat.eqb b 0); lia. Qed.
Definition Tmk (t : tst) (g : gB) (t' : tst) : Prop :=
  let '(K, c) := t in let '(K', c') := t' in let '(rho, glo, ghi) := g in let '(k, hl, q, bp) := K in
  64 <= q /\ (1 <= c)%Z /\ kmk K rho = Some K' /\ (mkGc k bp q <= glo)%Z /\ (UU * (ghi + 28) <= (c - c') * zlK K')%Z.
Theorem Tmk_ok s t g h t' : Tmk t g t' -> fitsT s t -> inGZ h g -> exists s', vmk s h = Some s' /\ fitsT s' t'.
Proof.
  destruct t as [K c], t' as [K' c'], g as [[rho glo] ghi]. destruct K as [[[k0 hl] q0] bp] eqn:EK.
  intros (Hq & Hc & HK & HG & HD) [HF (m & HM & Hm)] [Hr Hh]. rewrite <- EK in HF.
  pose proof (marg_BQ s K c m HF ltac:(subst K; exact Hq) Hc Hm) as HB.
  destruct s as [[[k Hd] q] Iv]. pose proof HF as HF0. subst K. destruct HF as (<- & HL & <- & Hb). cbn [qK] in HB.
  destruct (vmk_mgR k Hd q Iv h m ltac:(lia) HM HB ltac:(pose proof (mkGc_ok k bp (bres Iv) q Hb); lia)) as (s' & E & HM' & HZ).
  exists s'. split; [exact E|]. rewrite <- Hr in HK. pose proof (vmk_sk _ h s' _ K' E HF0 HK) as HF'.
  split; [exact HF'|]. exists (mkM k (bres Iv) m (Z.of_N h)). split; [exact HM'|].
  rewrite <- (zl_fits s' K' HF') in HD.
  apply (marg_step c c' (zl (k, Hd, q, Iv)) (zl s') (mkR k (bres Iv)) m _ (Z.of_N h) 28 (mkR_nn _ _) HZ Hm (mkM_le _ _ _ _)).
  pose proof UU_pos. assert (UU * (Z.of_N h + 28) <= UU * (ghi + 28))%Z by (apply Z.mul_le_mono_nonneg_l; lia). lia.
Qed.
Lemma kend_law k hl q bp o rho K' b : kend (k, hl, q, bp) o rho = Some K' -> bokP bp b -> endlaw k o b = true.
Proof.
  unfold kend, bokP, endlaw. intros HK HB.
  destruct k; destruct bp as [|[|[|[|[|[|bp]]]]]]; destruct b as [|[|[|[|b]]]]; destruct o; cbn in HK |- *; try reflexivity; try discriminate HK; exfalso; lia.
Qed.
Lemma endM_eq k o b m g : (endR k o b * m = 2 * endM k o b m g + 2 * g + 2 * 256)%Z.
Proof. unfold endR, endM. destruct k, o; try lia; destruct (Nat.eqb b 1); lia. Qed.
Lemma endR_nn k o b : (0 <= endR k o b)%Z.
Proof. unfold endR. destruct k, o; try lia; destruct (Nat.eqb b 1); lia. Qed.
Definition Tend (t : tst) (o : bool) (g : gB) (t' : tst) : Prop :=
  let '(K, c) := t in let '(K', c') := t' in let '(rho, glo, ghi) := g in
  64 <= qK K /\ (1 <= c)%Z /\ kend K o rho = Some K' /\ (BQ (qK K) <= glo)%Z /\ (UU * (ghi + 256) <= (c - c') * zlK K')%Z.
Theorem Tend_ok s t o g h t' : Tend t o g t' -> fitsT s t -> inGZ h g -> exists s', vend s o h = Some s' /\ fitsT s' t'.
Proof.
  destruct t as [K c], t' as [K' c'], g as [[rho glo] ghi].
  intros (Hq & Hc & HK & HG & HD) [HF (m & HM & Hm)] [Hr Hh].
  pose proof (marg_BQ s K c m HF Hq Hc Hm) as HB.
  destruct s as [[[k Hd] q] Iv]. destruct K as [[[k0 hl] q0] bp]. pose proof HF as HF0. destruct HF as (<- & HL & <- & Hb). cbn [qK] in *.
  destruct (vend_mg k Hd q Iv o h m ltac:(lia) HM HB ltac:(lia) (kend_law _ _ _ _ _ _ _ _ HK Hb)) as (s' & E & HM' & HZ).
  exists s'. split; [exact E|]. rewrite <- Hr in HK. pose proof (vend_sk _ o h s' _ K' E HF0 HK) as HF'.
  split; [exact HF'|]. exists (endM k o (bres Iv) m (Z.of_N h)). split; [exact HM'|].
  rewrite <- (zl_fits s' K' HF') in HD.
  apply (marg_step c c' (zl (k, Hd, q, Iv)) (zl s') (endR k o (bres Iv)) m _ (Z.of_N h) 256 (endR_nn _ _ _) HZ Hm).
  - rewrite (endM_eq k o (bres Iv) m (Z.of_N h)). lia.
  - pose proof UU_pos. assert (UU * (Z.of_N h + 256) <= UU * (ghi + 256))%Z by (apply Z.mul_le_mono_nonneg_l; lia). lia.
Qed.
Lemma kfrzX_law k hl q bp K' b : kfrzX (k, hl, q, bp) = Some K' -> bokP bp b -> frzlaw k b = true.
Proof.
  unfold kfrzX, kfrz, bokP, frzlaw. intros HK HB.
  destruct k; destruct bp as [|[|[|[|[|[|bp]]]]]]; destruct b as [|[|[|[|b]]]]; cbn in HK |- *; try reflexivity; try discriminate HK; exfalso; lia.
Qed.
Definition fzOK (p : nat) : Prop := fzcl p = 7 * p + 11.
Definition kK (K : skel) : kd := let '(k, _, _, _) := K in k.
Definition Tfrz (t : tst) (p : nat) (glo : Z) (t' : tst) : Prop :=
  let '(K, c) := t in let '(K', c') := t' in
  64 <= qK K /\ (1 <= c)%Z /\ kfrzX K = Some K' /\ fzOK p /\ (if isV (kK K) then 3 <= p else 1 <= p) /\
  (Z.of_N (if isV (kK K) then bneedV p else bneed p) <= glo)%Z /\
  (BQ (qK K) <= frzroom (kK K) p)%Z /\ (UU * (frzroom (kK K) p + 40) <= (c - c') * zlK K')%Z.
Theorem Tfrz_ok s t p glo g2 t' : Tfrz t p glo t' -> fitsT s t -> (glo <= Z.of_N g2)%Z -> exists s', vfrzX s p g2 = Some s' /\ fitsT s' t'.
Proof.
  destruct t as [K c], t' as [K' c'].
  intros (Hq & Hc & HK & HO & Hp & Hbn & HR & HD) [HF (m & HM & Hm)] Hg.
  pose proof (marg_BQ s K c m HF Hq Hc Hm) as HB.
  destruct s as [[[k Hd] q] Iv]. destruct K as [[[k0 hl] q0] bp]. pose proof HF as HF0. destruct HF as (<- & HL & <- & Hb). cbn [qK kK] in *.
  assert (HC : (if isV k then bchkV p g2 else bchk p g2) = true).
  { unfold fzOK in HO. destruct (isV k); unfold bchkV, bchk; rewrite HO, Nat.eqb_refl;
      (apply andb_true_iff; split; [apply andb_true_iff; split; [apply Nat.leb_le; lia|reflexivity]|apply N.leb_le; lia]). }
  destruct (vfrzX_mg k Hd q Iv p g2 m ltac:(lia) HM HB HR HC (kfrzX_law _ _ _ _ _ _ HK Hb)) as (s' & E & HM' & HZ).
  exists s'. split; [exact E|]. pose proof (vfrzX_sk _ p g2 s' _ K' E HF0 HK) as HF'.
  split; [exact HF'|]. exists (frzM k m (frzroom k p)). split; [exact HM'|].
  rewrite <- (zl_fits s' K' HF') in HD.
  apply (marg_step c c' (zl (k, Hd, q, Iv)) (zl s') (if isV k then 1 else 4) m _ (frzroom k p) 40 ltac:(destruct (isV k); lia) HZ Hm); [|exact HD].
  unfold frzM. destruct (isV k); lia.
Qed.
Lemma p4_addZ a b : p4 (a + b) = (p4 a * p4 b)%Z.
Proof. rewrite !p4_eq, Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. Qed.
Lemma absI_bd q0 n : forall I, (p4 n * (I - p4 (q0 + n)) <= absI I (dsegN q0 n) <= p4 n * I)%Z.
Proof.
  induction n as [|n IH]; intro I.
  - cbn [dsegN absI]. change (p4 0) with 1%Z. pose proof (p4_pos (q0 + 0)). lia.
  - cbn [dsegN absI]. specialize (IH (4 * I + 4 - Z.of_N (6 * lin3e0_fastphi.LpF (q0 + n)))%Z).
    pose proof (six_LZ (q0 + n)) as E6. rewrite <- p4_eq in E6. replace (q0 + S n) with (S (q0 + n)) by lia. rewrite !p4S'.
    pose proof (p4_pos (q0 + n)) as PA. pose proof (p4_pos n) as PN. set (A := p4 (q0 + n)) in *. set (P := p4 n) in *.
    rewrite E6 in *.
    assert (P * (4 * I - 16 * A) <= P * (4 * I + 4 - (8 * A - 2) - A))%Z by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (P * (4 * I + 4 - (8 * A - 2)) <= P * (4 * I))%Z by (apply Z.mul_le_mono_nonneg_l; lia).
    replace (4 * P * (I - 4 * A))%Z with (P * (4 * I - 16 * A))%Z by ring. replace (4 * P * I)%Z with (P * (4 * I))%Z by ring. lia.
Qed.
Lemma Mg_scale k Hd q I m n F a : Mg (k, Hd, q, I) m -> (p4 n * (I - a) <= F <= p4 n * I)%Z -> (0 <= a)%Z ->
  Mg (k, Hd, q + n, F) (p4 n * (m - a)).
Proof.
  intros HM HF Ha. unfold Mg in *. replace (q + n) with (n + q) by lia. rewrite (p4_addZ n q). pose proof (p4_pos n) as PN.
  set (P := p4 n) in *. set (B := p4 q) in *.
  assert (E1 : (P * (I - a) = P * I - P * a)%Z) by ring. assert (E2 : (P * (m - a) = P * m - P * a)%Z) by ring.
  assert (Ea : (0 <= P * a)%Z) by (apply Z.mul_nonneg_nonneg; lia).
  destruct Hd as [|hd [|hd2 Hd]]; [| |contradiction].
  - destruct HM as [HM|HM]; [left|right].
    + assert (P * m <= P * I)%Z by (apply Z.mul_le_mono_nonneg_l; lia).
      assert (P * I <= P * (2 * B - m))%Z by (apply Z.mul_le_mono_nonneg_l; lia).
      replace (P * (2 * B - m))%Z with (2 * (P * B) - P * m)%Z in * by ring. lia.
    + assert (P * (2 * B + m) <= P * I)%Z by (apply Z.mul_le_mono_nonneg_l; lia).
      assert (P * I <= P * (4 * B - m))%Z by (apply Z.mul_le_mono_nonneg_l; lia).
      replace (P * (2 * B + m))%Z with (2 * (P * B) + P * m)%Z in * by ring.
      replace (P * (4 * B - m))%Z with (4 * (P * B) - P * m)%Z in * by ring. lia.
  - destruct HM as [Hh HM]. split; [exact Hh|].
    assert (P * m <= P * (I + Z.of_nat hd * (4 * B)))%Z by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (P * (I + Z.of_nat hd * (4 * B)) <= P * (4 * B - m))%Z by (apply Z.mul_le_mono_nonneg_l; lia).
    replace (P * (I + Z.of_nat hd * (4 * B)))%Z with (P * I + Z.of_nat hd * (4 * (P * B)))%Z in * by ring.
    replace (P * (4 * B - m))%Z with (4 * (P * B) - P * m)%Z in * by ring. lia.
Qed.
Lemma Mg_low k Hd q I m : Mg (k, Hd, q, I) m -> (m <= I + hv Hd * p4 (S q))%Z.
Proof.
  unfold Mg. rewrite p4S'. pose proof (p4_pos q). destruct Hd as [|hd [|hd2 Hd]]; [| |contradiction]; cbn [hv].
  - intros [H0|H0]; lia.
  - intros [_ H0]. lia.
Qed.
Definition Ttr2 (t : tst) (q0 n : nat) (t' : tst) : Prop :=
  let '(K, c) := t in let '(K', c') := t' in let '(k, hl, q, bp) := K in
  k <> KV /\ bp = 2 /\ (0 <= c')%Z /\ K' = (k, hl, q + n, 2) /\ (UU * p4 (q0 + n) <= (c - c') * zlK K)%Z.
Theorem Ttr2_ok s t q0 n t' : Ttr2 t q0 n t' -> fitsT s t -> exists s', vtrainD s q0 n = Some s' /\ fitsT s' t'.
Proof.
  destruct t as [K c], t' as [K' c']. destruct K as [[[k0 hl] q1] bp] eqn:EK.
  intros (Hk & -> & Hc' & -> & HD) [HF (m & HM & Hm)]. rewrite <- EK in HD.
  destruct s as [[[k Hd] q] Iv]. pose proof HF as HF0. destruct HF as (<- & HL & <- & Hb).
  assert (EB : bres Iv = 2) by (unfold bokP in Hb; lia).
  pose proof (absI_bd q0 n Iv) as HA. pose proof (p4_pos (q0 + n)) as PA. pose proof (p4_pos n) as PN. pose proof UU_pos as UP.
  rewrite <- (zl_fits _ K ltac:(subst K; exact HF0)) in HD.
  pose proof (zl_pos (k, Hd, q, Iv)) as ZP.
  assert (Hma : (p4 (q0 + n) <= m)%Z).
  { apply (Z.mul_le_mono_pos_l _ _ UU UP).
    assert (c' * zl (k, Hd, q, Iv) >= 0)%Z by (apply Z.le_ge, Z.mul_nonneg_nonneg; lia).
    replace ((c - c') * zl (k, Hd, q, Iv))%Z with (c * zl (k, Hd, q, Iv) - c' * zl (k, Hd, q, Iv))%Z in HD by ring. lia. }
  pose proof (Mg_scale k Hd q Iv m n _ (p4 (q0 + n)) HM HA ltac:(lia)) as HM'.
  assert (HR2 : bres (absI Iv (dsegN q0 n)) = 2) by (apply absI_res2; exact EB).
  exists (k, Hd, q + n, absIseg q0 n Iv). split.
  - apply train2; [exact Hk|exact EB|]. rewrite absIseg_eq. unfold lval. rewrite HR2.
    pose proof (Mg_low _ _ _ _ _ HM') as HL0.
    assert (0 <= p4 n * (m - p4 (q0 + n)))%Z by (apply Z.mul_nonneg_nonneg; lia). lia.
  - rewrite absIseg_eq. split.
    + unfold fits. split; [reflexivity|]. split; [exact HL|]. split; [reflexivity|]. left. split; [lia|exact HR2].
    + exists (p4 n * (m - p4 (q0 + n)))%Z. split; [exact HM'|].
      assert (EZ : zl (k, Hd, q + n, absI Iv (dsegN q0 n)) = (p4 n * zl (k, Hd, q, Iv))%Z).
      { unfold zl. replace (q + n) with (n + q) by lia. rewrite (p4_addZ n q). destruct Hd; ring. }
      rewrite EZ.
      assert (c' * zl (k, Hd, q, Iv) <= UU * (m - p4 (q0 + n)))%Z.
      { replace ((c - c') * zl (k, Hd, q, Iv))%Z with (c * zl (k, Hd, q, Iv) - c' * zl (k, Hd, q, Iv))%Z in HD by ring. lia. }
      assert (p4 n * (c' * zl (k, Hd, q, Iv)) <= p4 n * (UU * (m - p4 (q0 + n))))%Z by (apply Z.mul_le_mono_nonneg_l; lia).
      replace (c' * (p4 n * zl (k, Hd, q, Iv)))%Z with (p4 n * (c' * zl (k, Hd, q, Iv)))%Z by ring.
      replace (UU * (p4 n * (m - p4 (q0 + n))))%Z with (p4 n * (UU * (m - p4 (q0 + n))))%Z by ring. assumption.
Qed.
Inductive segB := SGm (g : gB) | SDt (q0 n : nat).
Fixpoint segsOK (gs : list N) (ss : list segB) : Prop :=
  match ss with
  | [] => gs = []
  | SGm g :: r => exists h t, gs = h :: t /\ inGZ h g /\ segsOK t r
  | SDt q0 n :: r => exists t, gs = dsegN q0 n ++ t /\ segsOK t r
  end.
Definition sixG (j : nat) : gB := (2, Z.of_N (6 * lin3e0_fastphi.LpF j), Z.of_N (6 * lin3e0_fastphi.LpF j)).
Inductive Tsegs : tst -> list segB -> tst -> Prop :=
| Ts_nil t : Tsegs t [] t
| Ts_mk t g t1 r t' : Tmk t g t1 -> Tsegs t1 r t' -> Tsegs t (SGm g :: r) t'
| Ts_d0 t q0 r t' : Tsegs t r t' -> Tsegs t (SDt q0 0 :: r) t'
| Ts_d1 t q0 n t1 r t' : Tmk t (sixG (q0 + n)) t1 -> Tsegs t1 (SDt q0 n :: r) t' -> Tsegs t (SDt q0 (S n) :: r) t'
| Ts_d2 t q0 n t1 r t' : Ttr2 t q0 n t1 -> Tsegs t1 r t' -> Tsegs t (SDt q0 n :: r) t'.
Theorem Tsegs_ok t ss t' : Tsegs t ss t' -> forall gs s, segsOK gs ss -> fitsT s t -> exists s', vtrain s gs = Some s' /\ fitsT s' t'.
Proof.
  induction 1 as [t|t g t1 r t' HT HR IH|t q0 r t' HR IH|t q0 n t1 r t' HT HR IH|t q0 n t1 r t' HT HR IH]; intros gs s HG HS; cbn [segsOK] in HG.
  - subst gs. exists s. split; [reflexivity|exact HS].
  - destruct HG as (h & tl & -> & Hh & HG). destruct (Tmk_ok s t g h t1 HT HS Hh) as (s1 & E1 & HS1).
    destruct (IH tl s1 HG HS1) as (s' & E & HS'). exists s'. split; [|exact HS']. cbn [vtrain]. rewrite E1. exact E.
  - destruct HG as (tl & -> & HG). cbn [dsegN app]. exact (IH tl s HG HS).
  - destruct HG as (tl & -> & HG). cbn [dsegN app].
    assert (Hh : inGZ (6 * lin3e0_fastphi.LpF (q0 + n)) (sixG (q0 + n))) by (unfold inGZ, sixG; split; [apply six_res|lia]).
    destruct (Tmk_ok s t _ _ t1 HT HS Hh) as (s1 & E1 & HS1).
    destruct (IH (dsegN q0 n ++ tl) s1 ltac:(cbn [segsOK]; exists tl; split; [reflexivity|exact HG]) HS1) as (s' & E & HS').
    exists s'. split; [|exact HS']. cbn [vtrain]. rewrite E1. exact E.
  - destruct HG as (tl & -> & HG). destruct (Ttr2_ok s t q0 n t1 HT HS) as (s1 & E1 & HS1).
    destruct (IH tl s1 HG HS1) as (s' & E & HS'). exists s'. split; [|exact HS']. rewrite vtrain_app, <- vtrainD_eq, E1. exact E.
Qed.
Inductive objB := BA (ss : list segB) (g : gB) | BB (p : nat) (g2 : gB) | BT (ss : list segB) (g : gB).
Definition inOB (o : sobj) (x : objB) : Prop :=
  match o, x with
  | OA gs g, BA ss gi => segsOK gs ss /\ inGZ g gi
  | OB p g2, BB p' gi => p = p' /\ inGZ g2 gi
  | OT hs g, BT ss gi => segsOK hs ss /\ inGZ g gi
  | _, _ => False
  end.
Definition gloOf (g : gB) : Z := let '(_, glo, _) := g in glo.
Inductive Tobj : tst -> objB -> tst -> Prop :=
| To_A t ss g t1 t' : Tsegs t ss t1 -> Tend t1 true g t' -> Tobj t (BA ss g) t'
| To_T t ss g t1 t' : Tsegs t ss t1 -> Tend t1 false g t' -> Tobj t (BT ss g) t'
| To_B t p g2 t1 t2 t' : Tfrz t p (gloOf g2) t1 ->
    Tsegs t1 [SDt 0 (if isV (kK (fst t)) then p - 1 else p)] t2 ->
    Tend t2 false (subGZ g2 (if isV (kK (fst t)) then bneedV p else bneed p)) t' -> Tobj t (BB p g2) t'.
Lemma fitsT_kind s t : fitsT s t -> kK (fst t) = kOf s.
Proof. destruct t as [K c]. intros [HF _]. destruct s as [[[k Hd] q] Iv], K as [[[k0 hl] q0] bp]. destruct HF as (<- & _). reflexivity. Qed.
Theorem Tobj_ok t x t' : Tobj t x t' -> forall o s, inOB o x -> fitsT s t -> exists s', vobjX s o = Some s' /\ fitsT s' t'.
Proof.
  destruct 1 as [t ss g t1 t' H1 H2|t ss g t1 t' H1 H2|t p g2 t1 t2 t' H1 H2 H3]; intros o s HO HS.
  - destruct o as [gs g0|p g0|hs g0]; cbn [inOB] in HO; try contradiction. destruct HO as [HO1 HO2].
    destruct (Tsegs_ok t ss t1 H1 gs s HO1 HS) as (s1 & E1 & HS1). destruct (Tend_ok s1 t1 true g g0 t' H2 HS1 HO2) as (s' & E2 & HS').
    exists s'. split; [|exact HS']. cbn [vobjX vobj]. rewrite E1. exact E2.
  - destruct o as [gs g0|p g0|hs g0]; cbn [inOB] in HO; try contradiction. destruct HO as [HO1 HO2].
    destruct (Tsegs_ok t ss t1 H1 hs s HO1 HS) as (s1 & E1 & HS1). destruct (Tend_ok s1 t1 false g g0 t' H2 HS1 HO2) as (s' & E2 & HS').
    exists s'. split; [|exact HS']. cbn [vobjX vobj]. rewrite E1. exact E2.
  - destruct o as [gs g0|p0 g0|hs g0]; cbn [inOB] in HO; try contradiction. destruct HO as [<- HO2].
    rewrite (fitsT_kind s t HS) in *.
    assert (Hlo : (gloOf g2 <= Z.of_N g0)%Z) by (destruct g2 as [[rho glo] ghi]; destruct HO2 as [_ HO2]; cbn [gloOf]; lia).
    destruct (Tfrz_ok s t p0 _ g0 t1 H1 HS Hlo) as (s1 & E1 & HS1).
    destruct (Tsegs_ok t1 _ t2 H2 (dsegN 0 (if isV (kOf s) then p0 - 1 else p0)) s1
                ltac:(cbn [segsOK]; exists (@nil N); split; [rewrite app_nil_r; reflexivity|reflexivity]) HS1) as (s2 & E2 & HS2).
    assert (Hbn : (Z.of_N (if isV (kOf s) then bneedV p0 else bneed p0) <= gloOf g2)%Z).
    { destruct t as [K c], t1 as [K1 c1]. destruct H1 as (_ & _ & _ & _ & _ & Hb & _). pose proof (fitsT_kind s (K, c) HS) as EK. cbn [fst] in EK. rewrite EK in Hb. exact Hb. }
    pose proof (subGZ_ok g0 g2 _ HO2 ltac:(destruct g2 as [[rho glo] ghi]; exact Hbn)) as HG'.
    destruct (Tend_ok s2 t2 false _ _ t' H3 HS2 HG') as (s' & E3 & HS').
    exists s'. split; [|exact HS']. cbn [vobjX]. rewrite E1. unfold pX, bnX. rewrite dtsN_dseg, E2. exact E3.
Qed.
Inductive itB := JOb (x : objB) | JMb (g : gB).
Definition inItB (it : item) (j : itB) : Prop :=
  match it, j with XO o, JOb x => inOB o x | XM h, JMb g => inGZ h g | _, _ => False end.
Inductive TG : tst -> list itB -> tst -> Prop :=
| TG_nil t : TG t [] t
| TG_obj t x t1 r t' : Tobj t x t1 -> TG t1 r t' -> TG t (JOb x :: r) t'
| TG_mk t g t1 r t' : Tmk t g t1 -> TG t1 r t' -> TG t (JMb g :: r) t'.
Theorem TG_fold t xs t' : TG t xs t' -> forall its s, Forall2 inItB its xs -> fitsT s t ->
  exists s', vsweepY s its = Some s' /\ fitsT s' t'.
Proof.
  induction 1 as [t|t x t1 r t2 H1 HR IH|t g t1 r t2 H1 HR IH]; intros its s HI HS.
  - inversion HI; subst. exists s. split; [reflexivity|exact HS].
  - inversion HI as [|it y its' r' Hit HI']; subst. destruct it as [o|h]; cbn [inItB] in Hit; [|contradiction].
    destruct (Tobj_ok t x t1 H1 o s Hit HS) as (s1 & E1 & HS1). destruct (IH its' s1 HI' HS1) as (s' & E & HS').
    exists s'. split; [|exact HS']. cbn [vsweepY vitemX]. rewrite E1. exact E.
  - inversion HI as [|it y its' r' Hit HI']; subst. destruct it as [o|h]; cbn [inItB] in Hit; [contradiction|].
    destruct (Tmk_ok s t g h t1 H1 HS Hit) as (s1 & E1 & HS1). destruct (IH its' s1 HI' HS1) as (s' & E & HS').
    exists s'. split; [|exact HS']. cbn [vsweepY vitemX]. rewrite E1. exact E.
Qed.
Lemma vsweepY_app a : forall s b, vsweepY s (a ++ b) = match vsweepY s a with Some s1 => vsweepY s1 b | None => None end.
Proof. induction a as [|x a IH]; intros s b; [reflexivity|]. cbn [app vsweepY]. destruct (vitemX s x); [apply IH|reflexivity]. Qed.
Lemma itemsV_app a : forall b rr, itemsV (a ++ b) rr = itemsV a (itemsV b rr).
Proof. induction a as [|x a IH]; intros b rr; [reflexivity|]. destruct x; cbn [app itemsV]; rewrite IH; reflexivity. Qed.
Definition TendF (t : tst) (o : bool) (k' : kd) (hl' q' : nat) (c' : Z) : Prop :=
  forall rho, rho < 4 -> Tend t o (rho, BQ (qK (fst t)), BQ (qK (fst t))) ((k', hl', q', rho), c').
Lemma p4_15 P : 15 <= P -> (4 * p4 P = UU * p4 (P - 15))%Z.
Proof. intro H. replace P with (15 + (P - 15)) at 1 by lia. rewrite p4_addZ. unfold UU. change (2 ^ 32)%Z with 4294967296%Z. change (p4 15) with 1073741824%Z. lia. Qed.
Lemma fitsT_endO s P rho c : fitsT s ((KV, 1, P, rho), c) -> (1 <= c)%Z -> 64 <= P ->
  exists hh If, s = (KV, [hh], P, If) /\ hh <= 1 /\ (12 * Z.of_nat P + 3 <= If + Z.of_nat hh * p4 (S P))%Z /\
    (p4 (P - 15) <= If + Z.of_nat hh * p4 (S P))%Z /\ (0 <= If + p4 (S P))%Z.
Proof.
  intros [HF (m & HM & Hm)] Hc HP. pose proof (marg_BQ s _ c m HF HP Hc Hm) as HB. cbn [qK] in HB. pose proof (BQ_ge P) as BG.
  destruct s as [[[k Hd] q] Iv]. destruct HF as (-> & HL & -> & _).
  destruct Hd as [|hh [|h2 Hd]]; try discriminate HL. exists hh, Iv. split; [reflexivity|].
  destruct HM as [Hh HM]. split; [exact Hh|]. rewrite p4S'. pose proof (p4_pos P) as PP. pose proof (p4_pos (P - 15)) as PQ. pose proof UU_pos as UP.
  unfold zl in Hm. rewrite (p4_15 P ltac:(lia)) in Hm.
  assert (Hmm : (p4 (P - 15) <= m)%Z).
  { apply (Z.mul_le_mono_pos_l _ _ UU UP). assert (1 * (UU * p4 (P - 15)) <= c * (UU * p4 (P - 15)))%Z by (apply Z.mul_le_mono_nonneg_r; lia). lia. }
  split; [lia|]. split; [lia|]. nia.
Qed.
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
  pose proof (p4_pos q) as PP. pose proof UU_pos as UP. pose proof (BQ_UU q Hq) as BU. pose proof (BQ_nn q) as BN.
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
  assert (A1 : (4 * (ca * Zq) <= 4 * (UU * a))%Z) by lia. assert (B1 : (4 * (cb * Zq) <= 4 * (UU * b))%Z) by lia.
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

Module lin3e612_bound.
Import Individual62 lin3e107_frzv lin3e107_sweep lin3e123_tg lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition cost1 q := (4*(mvn (2*q) q+1)+12*q)%nat.
Lemma mvn_margin q p : (64<=p)%nat -> (q<=3*(S p))%nat ->
 2*Z.of_nat (cost1 q)+64*Z.of_nat q+200<=p4 p.
Proof.
 intros P Q. pose proof (pow4_grow p P) as B.
 assert (X: (Z.of_nat q+1)^4<=(3*(Z.of_nat p+2))^4)
  by (apply Z.pow_le_mono_l;lia).
 unfold cost1. rewrite Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_add,<-mvn_Z,Nat2Z.inj_mul.
 unfold mvnZ. change (Z.of_nat 4) with 4. change (Z.of_nat 2) with 2.
 change (Z.of_nat 12) with 12. change (Z.of_nat 1) with 1.
 change (2^43) with 8796093022208 in B.
 ring_simplify in B. ring_simplify in X. ring_simplify. nia.
Qed.
End lin3e612_bound.
