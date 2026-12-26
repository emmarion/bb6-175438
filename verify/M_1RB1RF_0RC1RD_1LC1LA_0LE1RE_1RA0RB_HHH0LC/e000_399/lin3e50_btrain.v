From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3c3_marker lin3s7_blk lin3e15_psi lin3e49_te.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Db : list Sym := [S1;S1;S1;S1;S1;S1;S0;S1;S1;S1;S1;S1;S1;S1].
Lemma cells_pbD X b : b <= 2 -> cellsW (X ++ [pb b; pD]) = cellsW X + b + 1.
Proof. intro H. rewrite cellsW_app'. destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia. Qed.
Section BT.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Hypothesis Jmp : forall P w X D G l n rr, okG w -> okG X -> length w = P -> length X = P -> 1 <= idx w -> 1 <= idx X ->
  (Ev w - Ev X = Z.of_N D)%Z -> 1 <= D -> D <= G ->
  idx X <= idx w /\
  cfgR l n (rg U w) (tc tE *> [S0]^^(N.to_nat G) *> rr) -[tm]->+
  cfgR l (3 * N.to_nat (idx w - idx X) + n) (rg U X) (tc tE *> [S0]^^(N.to_nat (G - D)) *> rr).
Lemma ident_b w b l n r : b <= 2 ->
  cfgR l n (rg U w) (tc tE *> [S0]^^(N.to_nat b) *> Db *> r) = cfgR l n (rg U (w ++ [pb b; pD])) (tc t1 *> r).
Proof.
  intro H.
  change (Db *> r) with (mk6 *> [S0]^^(N.to_nat 1) *> mk6 *> tc t1 *> r).
  rewrite (ident_m U w b l n _ H).
  rewrite (ident_m U (w ++ [pb b]) 1 l n (tc t1 *> r) ltac:(lia)).
  rewrite <- app_assoc. reflexivity.
Qed.
End BT.
