From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: the window test of the train jump (lin3e47_chain.trainChkND) with binary word lengths, for
   L3 = 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC.  lin3r14_win.validJ converts the unary word length (up to 31,382) eleven times a window;
   here it is converted once a call.   trainChkY = lin3s11_train.trainChkN,  trainStepY = lin3s11_train.trainStep. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_rules lin3t_round lin3k_phi lin3b1_jump.
From L3 Require Import lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s4_sim.
From L3 Require Import lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor lin3s8_chain lin3s8_absorb lin3r13_tlaw lin3r13_train lin3r14_win lin3r14_train lin3r14_mf lin3s10_lm lin3s11_tape lin3s11_frame lin3s11_train lin3s11_chain.
From L3 Require lin3e0_fastphi lin3c4_cdiv lin3e47_chain.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Definition jlY (hN : N) : nat := N.to_nat (N.log2 (4 * hN + 7) / 2 + 1).
Definition validY (nlo : nat) (hN Dlo : N) (j : nat) : bool :=
  if Nat.leb 1 j then if Nat.ltb j nlo then let q := (4 ^ N.of_nat j)%N in if (4 * hN + 7 <? q)%N then (q <=? 256 * (Dlo + 7))%N else false else false else false.
Lemma validY_eq nlo nhi Dlo j : validY nlo (N.of_nat nhi) Dlo j = validJ nlo nhi Dlo j.
Proof. unfold validY, validJ. destruct (Nat.leb 1 j); [|reflexivity]. destruct (Nat.ltb j nlo); [|reflexivity]. cbv zeta. destruct (_ <? _)%N; reflexivity. Qed.
Definition winY1 (nlo : nat) (hN Dlo u : N) (j : nat) : bool := if validY nlo hN Dlo j then lin3e47_chain.winOKD u j else false.
Definition winY (nlo : nat) (hN Dlo u : N) : bool :=
  let j := jlY hN in if winY1 nlo hN Dlo u j then true else if winY1 nlo hN Dlo u (S j) then true
    else if winY1 nlo hN Dlo u (S (S j)) then true else winY1 nlo hN Dlo u (S (S (S j))).
Lemma winY_eq nlo nhi Dlo u : winY nlo (N.of_nat nhi) Dlo u = winAny nlo nhi Dlo u.
Proof.
  rewrite <- lin3e47_chain.winAnyD_eq. unfold winY, lin3e47_chain.winAnyD, winY1. cbv zeta. cbn [existsb].
  change (jlY (N.of_nat nhi)) with (jl nhi). rewrite !validY_eq.
  repeat match goal with |- context [if validJ ?a ?b ?c ?d then _ else _] => destruct (validJ a b c d) end; cbn [andb orb];
  repeat match goal with |- context [lin3e47_chain.winOKD ?a ?b] => destruct (lin3e47_chain.winOKD a b) end; reflexivity.
Qed.
Lemma forallb_extY {A} (f g : A -> bool) l : (forall x, f x = g x) -> forallb f l = forallb g l.
Proof. intro H. induction l as [|a l IH]; [exact eq_refl|]. cbn [forallb]. rewrite H, IH. exact eq_refl. Qed.
Definition trainChkY (P : nat) (T0 D : N) (b : ps) (p0 M : nat) : bool :=
  if Nat.leb 1 M then if Nat.leb M p0 then if (2 * 4 ^ N.of_nat (S p0) <=? T0)%N then
  if (SzN (p0 - (M - 1)) (M - 1) <=? 4 ^ N.of_nat (M - 1) * (T0 + bD b))%N then
  let T0' := Z.of_N (T0 + bD b) in
  let Dlo := (D + 2 - bD b)%N in
  let J := Jw P M in
  let PN := N.of_nat P in
  if forallb (fun k => winY (P + k) (PN + N.of_nat k) Dlo (Z.to_N (UzC T0' p0 k))) (seq 0 (Nat.min M J)) then
    if Nat.leb M J then true else
      let hN := N.of_nat (P + M) in
      if winY P hN Dlo 0 then forallb (fun p => winY P hN Dlo (Z.to_N (vwin p J))) (seq (p0 - M + 1) (S (Nat.min (p0 - J) J) - (p0 - M + 1))) else false
  else false else false else false else false else false.
Lemma trainChkY_eq P T0 D b p0 M : trainChkY P T0 D b p0 M = trainChkN P T0 D b p0 M.
Proof.
  unfold trainChkY, trainChkN. cbv zeta.
  rewrite (forallb_extY (fun k => winY (P + k) (N.of_nat P + N.of_nat k) (D + 2 - bD b) (Z.to_N (UzC (Z.of_N (T0 + bD b)) p0 k)))
                        (fun k => winAny (P + k) (P + k) (D + 2 - bD b) (Z.to_N (UzC (Z.of_N (T0 + bD b)) p0 k))))
    by (intro k; rewrite <- Nat2N.inj_add; apply winY_eq).
  rewrite winY_eq.
  rewrite (forallb_extY (fun p => winY P (N.of_nat (P + M)) (D + 2 - bD b) (Z.to_N (vwin p (Jw P M))))
                        (fun p => winAny P (P + M) (D + 2 - bD b) (Z.to_N (vwin p (Jw P M)))))
    by (intro k; apply winY_eq).
  repeat match goal with |- (if ?x then _ else false) = _ => destruct x; [|rewrite ?andb_false_r; reflexivity] end.
  cbn [andb]. destruct (Nat.leb M (Jw P M)); [reflexivity|]. destruct (winAny P (P + M) _ 0); reflexivity.
Qed.
Definition trainStepY (F : fam) (f : fstate) (p0 k : nat) : option (N * fam * N * fstate) :=
  let '(LP, xm, rho, Dv, b) := f in
  if isChainFam F then if trainChkY (fsP F) (3 * rho - Dv) Dv b p0 k then
    let '(rho', Dv') := regStateF (fsP F) rho Dv b p0 k in
    let F' := famSn k F in
    let LP' := lin3e0_fastphi.LpF (fsP F + k) in
    Some (gS2C p0 k + Dv - Dv' - bD b, F', vOf F' xm LP' rho', (LP', xm, rho', Dv', pDp))%N
  else None else None.
Lemma trainStepY_eq F f p0 k : trainStepY F f p0 k = trainStep F f p0 k.
Proof.
  rewrite <- lin3e47_chain.trainStepW_eq. unfold trainStepY, lin3e47_chain.trainStepW. destruct f as [[[[LP xm] rho] Dv] b].
  rewrite trainChkY_eq, lin3e47_chain.trainChkND_eq. destruct (isChainFam F); [|reflexivity]. cbn [andb]. destruct (trainChkN _ _ _ _ _ _); reflexivity.
Qed.
