(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_z09_fold e48_to_e88_norm e50_to_e87_run e54_to_e121_law e98_to_e130_ind.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3perf_eb.
(* linear forms of blkFast, cOvN, usedFN, and ebF over them *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3s7_blk lin3e15_psi lin3e15_cross lin3e48_abse lin3e49_te
 lin3e50_sweep lin3e51_wakef lin3e54_wakez lin3e58_eb.
Local Open Scope N_scope.
Lemma blkW2_blkN P r : lin3e1b_fastphi2.blkW2 P r = blkN P r.
Proof. rewrite lin3e1b_fastphi2.blkW2_eq. apply lin3e0_fastphi.blkW_eq. Qed.
Definition cW (P : nat) : N := if snd (rnd (lin3e1b_fastphi2.blkW2 P 0)) then 4 else 0.
Lemma cW_eq P : cW P = cOvN P.
Proof. unfold cW, cOvN. rewrite blkW2_blkN, blkFast_eq. reflexivity. Qed.
Definition uW (q : nat) (s : N) : N :=
  3 * s + N.of_nat (lin3c7_place.cellsFNW (FE q t1) (s - s)) - N.of_nat (lin3c7_place.cellsFNW (FE q t1) s).
Lemma uW_eq q s : uW q s = usedFN (FE q t1) s s.
Proof. unfold uW, usedFN. rewrite !lin3c7_place.cellsFNW_eq. reflexivity. Qed.
Definition ebG (bl : nat -> N -> list ps) (us : nat -> N -> N) (co : nat -> N) (st : rst) (G h : N) : option (N * N) :=
  let '(Fm, rho, n) := st in
  match Fm with
  | FE q t1 =>
    if (Nat.leb 1 q && (rho <? lin3e0_fastphi.LpF q))%bool then
      let w := bl q rho in
      match adv q (Ev w) w G with
      | Some (X, b) =>
        if b =? 1 then
          let n1 := n + cellsW w + (G - b) - cellsW X in
          match trn0 8 X 0 with
          | Some (X1, w1, j0) =>
            match w1 with
            | [] => None
            | _ :: _ =>
              match rndc false (removelast w1), winx (last w1 pA) with
              | (v1, false, true), Some (y, z, c0) =>
                match normG 6 (v1 ++ [y; z]) 0 0 with
                | Some (Zf, j, k) =>
                  match okGS Zf with
                  | Some (l0, sl) =>
                    let rhoF := l0 - sl - 1 in
                    let used := 4 + N.of_nat c0 + 4 * k + us (S q) rhoF + co (S q) in
                    if used <=? h then Some (3 * rhoF + (n1 + 3 * j0 + 6 + 3 * j) + 4, h - used) else None
                  | None => None
                  end
                | None => None
                end
              | _, _ => None
              end
            end
          | None => None
          end
        else None
      | None => None
      end
    else None
  | _ => None
  end.
Lemma ebG_ext bl us co bl' us' co' : (forall q r, bl q r = bl' q r) -> (forall q r, us q r = us' q r) -> (forall q, co q = co' q) ->
  forall st G h, ebG bl us co st G h = ebG bl' us' co' st G h.
Proof.
  intros H1 H2 H3 [[F rho] n] G h. unfold ebG. destruct F; try reflexivity. rewrite H1.
  cbv beta zeta.
  repeat first [reflexivity | rewrite H2, H3 | match goal with |- match ?x with _ => _ end = match ?x with _ => _ end => destruct x end]; reflexivity.
Qed.
Definition ebW := ebG lin3e1b_fastphi2.blkW2 uW cW.
Lemma ebW_eq st G h : ebW st G h = ebF st G h.
Proof.
  transitivity (ebG blkFast (fun q r => usedFN (FE q t1) r r) cOvN st G h); [|reflexivity].
  apply ebG_ext; [intros; rewrite blkFast_eq; apply blkW2_blkN | exact uW_eq | exact cW_eq].
Qed.
End lin3perf_eb.

Module lin3e109_inst.
Import Znumtheory Zpow_facts lin3e109_cst lin3e54_e3end lin3e64_end.
Local Open Scope Z_scope.
Lemma l4_g : gOf 4 482 = Z.of_N z3_g2.
Proof. apply Z.eqb_eq. vm_compute. reflexivity. Qed.
Lemma l5_g : gOf 5 1953 = Z.of_N e4b_g2.
Proof. apply Z.eqb_eq. vm_compute. reflexivity. Qed.
Lemma l5_h : hOf 5 1953 = Z.of_N e4_h.
Proof. apply Z.eqb_eq. vm_compute. reflexivity. Qed.
End lin3e109_inst.
