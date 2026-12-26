From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: the jump searches of level four with the number of cells computed WITHOUT the word (lin3z09_blk.cellY), for
   L3 = 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC.  Every function is PROVEN EQUAL to the one it replaces:
     cellF Fm s        = cells of phiFNH2 Fm s
     jumpY             = lin3s5_absorb.jumpF           (CHAIN, ABSORB)
     jumpHint2Y        = lin3s5_child.jumpHint2        (CHILD)
     bsearchY, jumpKY  = lin3m3_child bsearchW, jumpKW (CHILD's head) *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_rules lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3e1b_sim9 lin3s2_train lin3m3_child lin3s5_child.
From L3 Require Import lin3s7_blk lin3s7_cells lin3z09_blk.
From L3 Require Import lin3z09_h2.
From L3 Require lin3e1b_fastphi2 lin3e0_fastphi lin3s5_absorb lin3s5_vdesc.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.

Lemma cellsD_mid A w : N.of_nat (cellsD (A ++ dg w ++ [0])%nat) = (N.of_nat (cellsD A) + 6 * N.of_nat (length w) + cellsW w + 3)%N.
Proof. rewrite !cellsD_app, !Nat2N.inj_add, cellsD_dg. cbn [cellsD]. lia. Qed.
Local Open Scope N_scope.
Definition cellsO (P : nat) (s : N) : N :=
  if s =? 0 then 13 + 6 * N.of_nat P + cellY P (lin3e0_fastphi.LpF P - 1)
  else let L := lin3e0_fastphi.LpF P in
    if s <=? L then 12 + 6 * N.of_nat P + cellY P (s - 1) else 11 + 6 * N.of_nat P + cellY P (s - L - 1).
Lemma cellsO_eq P s : cellsO P s = N.of_nat (cellsD (phiONH2 P s)).
Proof.
  unfold cellsO, phiONH2. cbv zeta.
  destruct (s =? 0); [|destruct (s <=? lin3e0_fastphi.LpF P)]; rewrite cellY_eq, blkY_eq;
    match goal with |- _ = N.of_nat (cellsD (2 :: ?d :: dg ?w ++ [0])%nat) =>
      change (2 :: d :: dg w ++ [0])%nat with ([2; d] ++ dg w ++ [0])%nat; rewrite (cellsD_mid [2; d]%nat w), blkN_length end; cbn [cellsD]; lia.
Qed.
Definition cellF (Fm : fam) (s : N) : N :=
  match Fm with
  | FE P T => 8 + 6 * N.of_nat P + cellY P s + N.of_nat (tlen T)
  | FO P T => cellsO P s + N.of_nat (tlen T)
  | _ => N.of_nat (lin3s5_absorb.cellsQ (phiFNH2 Fm s))
  end.
Lemma cellF_eq Fm s : cellF Fm s = N.of_nat (lin3s5_absorb.cellsQ (phiFNH2 Fm s)).
Proof.
  destruct Fm as [P T|P T|P|P]; try reflexivity; unfold cellF, lin3s5_absorb.cellsQ; cbn [phiFNH2 fst snd]; rewrite Nat2N.inj_add.
  all: first [rewrite cellsO_eq; reflexivity|idtac].
  all: rewrite cellY_eq, blkY_eq; change (2 :: dg (blkN P s) ++ [0])%nat with ([2] ++ dg (blkN P s) ++ [0])%nat;
    rewrite (cellsD_mid [2]%nat), blkN_length; cbn [cellsD]; lia.
Qed.

(* ---------- CHAIN / ABSORB ---------- *)
Definition uY (Fm : fam) (s k c0 : N) : N := 3 * k + cellF Fm (s - k) - c0.
Lemma uY_P Fm s k c0 : uY Fm s k (N.of_nat c0) = lin3s5_absorb.usedP Fm s k c0.
Proof. unfold uY, lin3s5_absorb.usedP. rewrite cellF_eq, lin3s5_absorb.cellsQ_eq, phiFNH2_eq. reflexivity. Qed.
Definition usedWQY (Fm : fam) (s k : N) : N := uY Fm s k (cellF Fm s).
Lemma usedWQY_eq Fm s k : usedWQY Fm s k = lin3s5_vdesc.usedWQ Fm s k.
Proof. unfold usedWQY, uY, lin3s5_vdesc.usedWQ. rewrite !cellF_eq, !phiFNH2_eq. reflexivity. Qed.
Fixpoint kdownFY (fuel : nat) (Fm : fam) (s G c0 k : N) {struct fuel} : N :=
  match fuel with
  | O => k
  | S f => let u := uY Fm s k c0 in
           if u <=? G then k else if k =? 0 then k else kdownFY f Fm s G c0 (k - ((u - G) / 3 + 1))
  end.
Lemma kdownFY_eq fuel : forall Fm s G c0 k, kdownFY fuel Fm s G (N.of_nat c0) k = lin3s5_absorb.kdownF fuel Fm s G c0 k.
Proof. induction fuel as [|f IH]; intros; [reflexivity|]. cbn [kdownFY lin3s5_absorb.kdownF]. rewrite uY_P, IH. reflexivity. Qed.
Fixpoint kupFY (fuel : nat) (Fm : fam) (s G c0 k : N) {struct fuel} : N :=
  match fuel with
  | O => k
  | S f => if s <=? k then k else if uY Fm s (k + 1) c0 <=? G then kupFY f Fm s G c0 (k + 1) else k
  end.
Lemma kupFY_eq fuel : forall Fm s G c0 k, kupFY fuel Fm s G (N.of_nat c0) k = lin3s5_absorb.kupF fuel Fm s G c0 k.
Proof. induction fuel as [|f IH]; intros; [reflexivity|]. cbn [kupFY lin3s5_absorb.kupF]. rewrite uY_P, IH. reflexivity. Qed.
Definition jumpY (fu : nat) (Fm : fam) (s G : N) : N :=
  let c0 := cellF Fm s in kupFY 8 Fm s G c0 (kdownFY fu Fm s G c0 (N.min s ((G + c0) / 3))).
Lemma jumpY_eq fu Fm s G : jumpY fu Fm s G = lin3s5_absorb.jumpF fu Fm s G.
Proof.
  unfold jumpY, lin3s5_absorb.jumpF. cbv zeta. rewrite cellF_eq, lin3s5_absorb.cellsQ_eq, phiFNH2_eq, kdownFY_eq, kupFY_eq. reflexivity.
Qed.

(* ---------- CHILD ---------- *)
Lemma phiOY_eq P s : phiONH2 P s = phiOW P s.
Proof. unfold phiONH2. rewrite !blkY_W2. exact eq_refl. Qed.
Definition uO (c0 : N) (P : nat) (s k : N) : N := 3 * k + cellsO P (s - k) - c0.
Lemma uO_eq c0 P s k : uO (N.of_nat c0) P s k = usedD c0 k (phiOW P (s - k)).
Proof. unfold uO, usedD. rewrite cellsO_eq, phiOY_eq. reflexivity. Qed.
Fixpoint kdownY (fuel : nat) (P : nat) (s G c0 k : N) : option N :=
  match fuel with
  | O => None
  | S f => let u := uO c0 P s k in if u <=? G then Some k else if k =? 0 then None else kdownY f P s G c0 (k - ((u - G) / 3 + 1))
  end.
Definition wk (P : nat) (s k : N) : N * list nat := (k, phiONH2 P (s - k)).
Lemma kdownY_eq fuel P s G c0 : forall k, option_map (wk P s) (kdownY fuel P s G (N.of_nat c0) k) = kdown fuel P s G c0 k.
Proof.
  induction fuel as [|f IH]; intro k; [reflexivity|]. cbn [kdownY kdown]. cbv zeta. rewrite uO_eq.
  destruct (_ <=? G); [cbn [option_map]; unfold wk; rewrite phiOY_eq; reflexivity|]. destruct (k =? 0); [reflexivity|apply IH].
Qed.
Fixpoint kupY (fuel : nat) (P : nat) (s G c0 k : N) : N :=
  match fuel with
  | O => k
  | S f => if s <=? k then k else if uO c0 P s (k + 1) <=? G then kupY f P s G c0 (k + 1) else k
  end.
Lemma kupY_eq fuel P s G c0 : forall k, wk P s (kupY fuel P s G (N.of_nat c0) k) = kup fuel P s G c0 k (phiONH2 P (s - k)).
Proof.
  induction fuel as [|f IH]; intro k; [reflexivity|]. cbn [kupY kup]. cbv zeta. rewrite uO_eq.
  destruct (s <=? k); [reflexivity|]. rewrite <- phiOY_eq. destruct (_ <=? G); [apply IH|reflexivity].
Qed.
Definition jumpHint2Y (fu : nat) (P : nat) (s G c0 : N) (dh : Z) : option (N * list nat) :=
  let k := Z.to_N ((Z.of_N G - 2 - dh) / 3) in
  let slow := fun _ : unit => match kdownY fu P s G c0 (N.min s ((G + c0) / 3)) with Some k0 => Some (wk P s (kupY fu P s G c0 k0)) | None => None end in
  if k <=? s then if uO c0 P s k + 2 =? G then Some (wk P s k) else slow tt else slow tt.
Lemma jumpHint2Y_eq fu P s G c0 dh : jumpHint2Y fu P s G (N.of_nat c0) dh = jumpHint2 fu P s G c0 dh.
Proof.
  unfold jumpHint2Y, jumpHint2, guessJ. cbv zeta. rewrite uO_eq.
  assert (E : match kdownY fu P s G (N.of_nat c0) (N.min s ((G + N.of_nat c0) / 3)) with
              | Some k0 => Some (wk P s (kupY fu P s G (N.of_nat c0) k0)) | None => None end = jumpHint fu P s G c0).
  { unfold jumpHint. rewrite <- kdownY_eq. destruct (kdownY _ _ _ _ _ _) as [k0|]; [|reflexivity].
    cbn [option_map]. unfold wk at 2. rewrite kupY_eq. reflexivity. }
  destruct (_ <=? s); [|exact E]. destruct (_ =? G); [unfold wk; rewrite phiOY_eq; reflexivity|exact E].
Qed.
Fixpoint bsearchY (fuel : nat) (F : fam) (s G c0 lo hi : N) : N :=
  match fuel with
  | O => lo
  | S f =>
    if hi <=? lo then lo else
    let mid := N.div2 (lo + hi + 1) in
    if uY F s mid c0 <=? G then bsearchY f F s G c0 mid hi else bsearchY f F s G c0 lo (mid - 1)
  end.
Lemma bsearchY_eq F s G : forall fuel lo hi, bsearchY fuel F s G (cellF F s) lo hi = bsearchW fuel F s G lo hi.
Proof.
  induction fuel as [|f IH]; intros lo hi; [reflexivity|]. cbn [bsearchY bsearchW]. cbv zeta. rewrite N.div2_div.
  change (uY F s ((lo + hi + 1) / 2) (cellF F s)) with (usedWQY F s ((lo + hi + 1) / 2)). rewrite usedWQY_eq, lin3s5_vdesc.usedWQ_eq, !IH. reflexivity.
Qed.
Definition jumpKY (F : fam) (s G : N) : N :=
  let c0 := cellF F s in
  let hi := N.min s ((G + c0) / 3) in
  let lo := hi - (2 * c0 + 8) in
  if uY F s lo c0 <=? G then bsearchY (2 * N.to_nat (N.size (hi - lo)) + 4) F s G c0 lo hi
  else bsearchY (2 * N.to_nat (N.size s) + 4) F s G c0 0 s.
Lemma jumpKY_eq F s G : jumpKY F s G = jumpKW F s G.
Proof.
  unfold jumpKY, jumpKW. cbv zeta. rewrite !bsearchY_eq.
  match goal with |- context [uY F s ?l (cellF F s)] => change (uY F s l (cellF F s)) with (usedWQY F s l) end.
  rewrite usedWQY_eq, lin3s5_vdesc.usedWQ_eq, cellF_eq, lin3s5_absorb.cellsQ_eq, phiFNH2_eq. reflexivity.
Qed.
