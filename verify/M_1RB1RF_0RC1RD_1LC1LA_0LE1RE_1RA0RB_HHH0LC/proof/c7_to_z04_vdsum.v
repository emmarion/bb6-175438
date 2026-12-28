(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c1_to_s8_bor d27_to_s14_ffast e0_to_e0_fastphi e15_to_e17_bval e17_to_e54_endl e1b_to_e1b_sim8 e47_to_s17_sim
 e50_to_e54_e3end r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e47_fast.
Import lin3b1_jump lin3s14_ltape lin3s14_rmac2 lin3k_phi lin3s14_ffast lin3s7_blk.
Ltac dmw rw := repeat first [progress rw | match goal with |- context [match ?x with _ => _ end] => destruct x end]; reflexivity.
Fixpoint findpN (fuel p q : nat) (qN : N) : option nat :=
  match fuel with
  | O => None
  | S f => if Nat.ltb p q then
             if N.leb (3 + (qN - N.of_nat p)) (LpN p) then Some p else findpN f (S p) q qN
           else None
  end.
Lemma findpN_eq fuel : forall p q, findpN fuel p q (N.of_nat q) = lin3s9_fresh.findp fuel p q.
Proof.
  induction fuel as [|f IH]; intros p q; [exact eq_refl|]. cbn [findpN lin3s9_fresh.findp].
  destruct (Nat.ltb_spec p q) as [H|H]; [|exact eq_refl].
  replace (3 + (N.of_nat q - N.of_nat p))%N with (N.of_nat (3 + (q - p))) by lia.
  rewrite IH. exact eq_refl.
Qed.
Definition fbAN (qN : N) (p : nat) : N :=
  (qN - N.of_nat p) + lin3s7_blk.cellsW (blkN p (LpN p - (1 + (qN - N.of_nat p)))).
Definition fbBN (qN : N) (p : nat) : N :=
  (qN - N.of_nat p) + lin3s7_blk.cellsW (blkN p (LpN p - (3 + (qN - N.of_nat p)))).
Definition fbCN (qN : N) (p : nat) : N :=
  if snd (rnd (blkN p (LpN p - (2 + ((qN - N.of_nat p) - 1))))) then 4 else 0.
Definition dBN (qN : N) (p : nat) : Z := (Z.of_N (fbAN qN p) - Z.of_N (fbBN qN p) + Z.of_N (fbCN qN p) - 6)%Z.
Lemma of_nat_sub q p : (N.of_nat q - N.of_nat p)%N = N.of_nat (q - p).
Proof. lia. Qed.
Lemma dBN_eq q p : dBN (N.of_nat q) p = dB q p.
Proof. unfold dBN, dB, fbAN, fbBN, fbCN, fbA, fbB, fbC. rewrite !of_nat_sub. exact eq_refl. Qed.
Lemma fbBN_eq q p : fbBN (N.of_nat q) p = fbB q p.
Proof. unfold fbBN, fbB. rewrite !of_nat_sub. exact eq_refl. Qed.
Definition lvlDN (q : nat) (qN : N) : option Z :=
  match findpN 64 1 q qN with
  | Some p => if N.ltb (N.log2 (fbBN qN p + 6)) (2 * qN + 3) then Some (dBN qN p) else None
  | None => None
  end.
Lemma lvlDN_eq q : lvlDN q (N.of_nat q) = lvlD q.
Proof.
  unfold lvlDN, lvlD. rewrite findpN_eq. destruct (lin3s9_fresh.findp 64 1 q) as [p|]; [|exact eq_refl].
  rewrite fbBN_eq, dBN_eq. replace (2 * N.of_nat q + 3)%N with (N.of_nat (2 * q + 3)) by lia. exact eq_refl.
Qed.
Fixpoint freshDN (fuel q : nat) (qN : N) : option Z :=
  if Nat.ltb q 2 then Some 0%Z else
  match fuel with
  | O => None
  | S f => match lvlDN q qN, freshDN f (q - 1) (qN - 1) with Some d, Some Dz => Some (d + Dz)%Z | _, _ => None end
  end.
Lemma freshDN_eq fuel : forall q, freshDN fuel q (N.of_nat q) = freshD fuel q.
Proof.
  induction fuel as [|f IH]; intro q; [exact eq_refl|]. cbn [freshDN freshD].
  destruct (Nat.ltb q 2); [exact eq_refl|]. rewrite lvlDN_eq.
  replace (N.of_nat q - 1)%N with (N.of_nat (q - 1)) by lia. rewrite IH. exact eq_refl.
Qed.
End lin3e47_fast.

Module lin3c7_place.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump.
Definition cellsFNW (Fm : fam) (s : N) : nat :=
  (rl (enc (fst (lin3e1b_fastphi2.phiFNW2 Fm s))) + tlen (snd (lin3e1b_fastphi2.phiFNW2 Fm s)))%nat.
Lemma cellsFNW_eq Fm s : cellsFNW Fm s = cellsFN Fm s.
Proof. unfold cellsFNW, cellsFN. rewrite lin3e1b_fastphi2.phiFNW2_eq. reflexivity. Qed.
End lin3c7_place.

Module lin3perf_eb.
(* linear forms of blkFast, cOvN, usedFN, and ebF over them *)
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e15_cross lin3e48_abse lin3e49_te lin3e50_sweep lin3e54_wakez lin3e58_eb.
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

Module lin3z04_vdsum.
Import lin3b1_jump lin3b2_rle lin3s3_ret lin3s14_ltape.
Local Open Scope N_scope.
Fixpoint toksF (t : N) (m : nat) (X : list run) : list run :=
  match m with O => X | S m' => (S0, 1) :: (S1, 2) :: (S0, 1) :: (S1, t) :: toksF (N.double (N.double t)) m' X end.
Lemma tok_dbl a : N.double (N.double (tok a)) = tok (S a).
Proof.
  unfold tok. rewrite !N.shiftl_1_l. replace (N.of_nat (2 * S a + 3)) with (N.succ (N.succ (N.of_nat (2 * a + 3)))) by lia.
  rewrite !N.pow_succ_r', !N.double_spec. lia.
Qed.
Lemma toksF_eq m : forall a X, toksF (tok a) m X = stackN (toksN a m) ++ X.
Proof. induction m as [|m IH]; intros a X; [reflexivity|]. cbn [toksF toksN stackN app]. rewrite tok_dbl, IH. reflexivity. Qed.
Fixpoint matF (ZL : list litem) : list run :=
  match ZL with [] => [] | LRuns l :: Z' => l ++ matF Z' | LTok a m :: Z' => toksF (tok a) m (matF Z') end.
Lemma matF_eq ZL : matF ZL = matL ZL.
Proof. induction ZL as [|[l|a m] Z IH]; [reflexivity| |]; cbn [matF matL]; rewrite ?toksF_eq, IH; reflexivity. Qed.
End lin3z04_vdsum.
