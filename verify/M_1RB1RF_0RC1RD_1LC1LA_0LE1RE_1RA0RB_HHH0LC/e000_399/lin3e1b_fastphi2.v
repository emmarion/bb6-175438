From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3e0_fastphi.
From Coq Require Import List Arith Lia NArith PArith.
Import ListNotations.
Local Open Scope N_scope.
Fixpoint walkF (ms : list N) (p jmin : nat) (L0 : N) (m : bool) (dl : N) (n : nat) (below : bool) (gap : nat)
  {struct n} : option (list ps * bool * N) :=
  match n with
  | O => Some ([], m, dl)
  | S n' =>
    match ms with
    | [] => None
    | t :: ms' =>
      match wstep1 t (if below then Some L0 else None) m dl with
      | None => None
      | Some (x, m', dl') =>
        match walkF ms' (p - 1) jmin L0 m' dl' n' (if below then true else Nat.eqb gap 1) (gap - 1) with
        | None => None
        | Some (ws, m2, dl2) => Some (x :: ws, m2, dl2)
        end
      end
    end
  end.
Lemma walkF_eq n : forall ms p jmin L0 m dl,
  walkF ms p jmin L0 m dl n (Nat.leb p jmin) (p - jmin) = walk ms p jmin L0 m dl n.
Proof.
  induction n as [|n IH]; intros ms p jmin L0 m dl; [reflexivity|].
  cbn [walkF walk]. destruct ms as [|t ms']; [reflexivity|].
  destruct (wstep1 t _ m dl) as [[[x m'] dl']|]; [|reflexivity].
  assert (E1 : (if Nat.leb p jmin then true else Nat.eqb (p - jmin) 1) = Nat.leb (p - 1) jmin).
  { destruct (Nat.leb_spec p jmin); destruct (Nat.leb_spec (p - 1) jmin); try reflexivity;
      [lia| |]; destruct (Nat.eqb_spec (p - jmin) 1); try reflexivity; lia. }
  assert (E2 : (p - jmin - 1 = p - 1 - jmin)%nat) by lia.
  rewrite E1, E2, IH. reflexivity.
Qed.
Definition blkW2 (P : nat) (rho : N) : list ps :=
  if Nat.ltb K0 P then
    let ds0 := digN (3 * rho + 1) in
    if Nat.leb (length ds0) (S P) then
      let ds := ds0 ++ repeat 0 (S P - length ds0) in
      let jm := fnz ds 0 in
      match walkF (rev_append ds []) P jm (lowv ds K0) false 0 (P - K0) (Nat.leb P jm) (P - jm) with
      | Some (ws, m, dl) => ws ++ blkN K0 ((Vm ds m K0 - dl - 1) / 3)
      | None => blkN P rho
      end
    else blkN P rho
  else blkN P rho.
Lemma blkW2_eq P rho : blkW2 P rho = blkW P rho.
Proof. unfold blkW2, blkW. rewrite walkF_eq. reflexivity. Qed.
Definition phiENW2 (P : nat) (rho : N) : list nat := (2 :: dg (blkW2 P rho) ++ [0])%nat.
Definition phiONW2 (P : nat) (s : N) : list nat :=
  if s =? 0 then (2 :: 2 :: dg (blkW2 P (LpF P - 1)) ++ [0])%nat
  else if s <=? LpF P then (2 :: 1 :: dg (blkW2 P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkW2 P (s - LpF P - 1)) ++ [0])%nat.
Definition phiVENW2 (P : nat) (rho : N) : list nat * tailT := (vbody [] (blkW2 P rho), vtail (blkW2 P rho)).
Definition phiVO_hwNW2 (P : nat) (s : N) : list nat * list ps :=
  if s =? 0 then ([2%nat], blkW2 P (LpF P - 1))
  else if s <=? LpF P then ([1%nat], blkW2 P (s - 1)) else ([0%nat], blkW2 P (s - LpF P - 1)).
Definition phiVONW2 (P : nat) (s : N) : list nat * tailT :=
  (vbody (fst (phiVO_hwNW2 P s)) (snd (phiVO_hwNW2 P s)), vtail (snd (phiVO_hwNW2 P s))).
Definition phiFNW2 (F : fam) (s : N) : list nat * tailT :=
  match F with
  | FE P T => (phiENW2 P s, T)
  | FO P T => (phiONW2 P s, T)
  | FVE P => phiVENW2 P s
  | FVO P => phiVONW2 P s
  end.
Theorem phiFNW2_eq F s : phiFNW2 F s = phiFN F s.
Proof.
  rewrite <- phiFNW_eq.
  destruct F as [P T|P T|P|P]; cbn [phiFNW2 phiFNW];
    unfold phiENW2, phiENW, phiONW2, phiONW, phiVENW2, phiVENW, phiVONW2, phiVONW, phiVO_hwNW2, phiVO_hwNW;
    rewrite ?blkW2_eq; reflexivity.
Qed.
