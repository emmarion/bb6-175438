From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3e51_wakef lin3e51_vbf lin3e82_word lin3e93_sweep lin3e105_skel lin3e107_sweep lin3e111_conv.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Definition frzlaw (k : kd) (b : nat) : bool := match k with KE => Nat.odd b | K1 => Nat.eqb b 3 | KV => Nat.eqb b 1 end.
Definition frzroom (k : kd) (p : nat) : Z := Z.of_N (6 * LpN (if isV k then p - 1 else p)).
Definition frzM (k : kd) (m room : Z) : Z := if isV k then (m / 2 - room - 4)%Z else (2 * m - room - 40)%Z.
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
Lemma zl_pos s : (0 < zl s)%Z.
Proof. destruct s as [[[k Hd] q] Iv]. unfold zl. pose proof (p4_pos q). destruct Hd; lia. Qed.
