From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3s10_core lin3s10_phi lin3s15_lift lin3s3_ret lin3s9_flev lin3s9_fresh lin3s9_tok.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_frame lin3s14_ltape lin3s14_lmove lin3e0_sim7 lin3s10_lm lin3s14_rfdesc lin3t_round lin3k_phi lin3b2_fast lin3s13_fdacc lin3s22_once lin3e47_frame lin3s14_ffast lin3s14_fdesc.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e47_fast lin3c7_h2 lin3c7_fin.
Local Open Scope nat_scope.
Ltac dmw rw := repeat first [progress rw | match goal with |- context [match ?x with _ => _ end] => destruct x end]; reflexivity.
Definition mklmvW2 (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkvW2 n L0 Dg T R')
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmvW2_eq c : mklmvW2 c = mklmv c.
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvW2, mklmv. dmw ltac:(rewrite ?mkvW2_eq). Qed.
Definition flevelB10H (q : nat) (T : tailT) (s : N) : option N :=
  if (tail_eqb T tE || tail_eqb T t1)%bool then
    match lin3s9_fresh.findp 64 1 q with
    | Some p =>
      if (s =? 2 * lin3e0_fastphi.LpF q - 2)%N then Some (lin3s9_fresh.freshB q p)
      else Some (usedWQH (FO q T) s s + lin3s9_flev.cF q p)%N
    | None => flevelB6 q T s
    end
  else flevelB6 q T s.
Lemma flevelB10H_eq q T s : flevelB10H q T s = flevelB10 q T s.
Proof.
  unfold flevelB10H, flevelB10. destruct (_ || _)%bool; [|reflexivity]. destruct (lin3s9_fresh.findp 64 1 q); [|reflexivity].
  destruct (s =? _)%N; [reflexivity|]. rewrite lin3s10_core.usedWQC_eq, usedWQH_eq. reflexivity.
Qed.
Definition fdescFH (fuel q : nat) (T : tailT) (s n G0 A : N) : nat * N * N * N :=
  match fuel with
  | O => (q, s, n, A)
  | S f =>
    if Nat.leb 2 q then
      match flevelB10H q T s with
      | Some b => if (A + b <=? G0)%N then
                    match fastRestW f (q - 1) T G0 (A + b)%N with
                    | Some r => r
                    | None => fdescS f (q - 1) T (fresh (q - 1)) 2%N G0 (A + b)%N
                    end
                  else (q, s, n, A)
      | None => (q, s, n, A)
      end
    else (q, s, n, A)
  end.
Lemma fdescFH_eq fuel q T s n G0 A : fdescFH fuel q T s n G0 A = fdescF fuel q T s n G0 A.
Proof.
  destruct fuel as [|f]; [exact eq_refl|]. cbn [fdescFH fdescF]. rewrite flevelB10H_eq.
  destruct (Nat.leb 2 q); [|exact eq_refl]. destruct (flevelB10 q T s) as [b|]; [|exact eq_refl].
  destruct (A + b <=? G0)%N; [|exact eq_refl]. rewrite fastRestW_eq. exact eq_refl.
Qed.
Definition fdesc_outFH (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * list litem) :=
  match vdec v with
  | Some (FO q Tq, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q Tq) s)))%bool then
      match fdescFH q q (vT v) s (vn v) G 0%N with
      | (q', s', n', A') =>
        if Nat.leb (q' + 3) q then
          Some (lm_out (lin3s3_ret.stackN (toksN (S q') 1)) n' (enc (lin3e1b_fastphi2.phiONW2 q' s')) (vT v)
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end),
                [LTok (S (S q')) (q - 2 - q'); LRuns (lin3s3_ret.stackN [2%N; lin3s9_tok.tokT q s (vn v)] ++ vL0 v)])
        else None
      end
    else None
  | _ => None
  end.
Lemma fdesc_outFH_eq v G Rt : fdesc_outFH v G Rt = fdesc_outF v G Rt.
Proof.
  unfold fdesc_outFH, fdesc_outF. destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try exact eq_refl.
  rewrite fdescFH_eq. destruct (_ && _ && _)%bool; [|exact eq_refl].
  destruct (fdescF q q (vT v) s (vn v) G 0%N) as [[[q' s'] n'] A']. rewrite lin3s10_phi.phiONC_eq. exact eq_refl.
Qed.
Definition try_fdescFH (v : lmv) (c : rcfg) : option (rcfg * list litem) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt => fdesc_outFH v G (Some Rt)
  | [] => fdesc_outFH v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | _ => None
  end
  else None.
Lemma try_fdescFH_eq v c : try_fdescFH v c = try_fdescF v c.
Proof.
  unfold try_fdescFH, try_fdescF. destruct (_ || _)%bool; [|exact eq_refl].
  destruct (vR v) as [|[[] G] Rt]; rewrite ?fdesc_outFH_eq; exact eq_refl.
Qed.
Definition fdescLRH (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvSW2 c with
      | Some v => if len3 v then match try_fdescFH v c with Some (c1, ZL1) => Some (((c1, Z), ZL1 ++ ZL), 0%N) | None => None end
                  else None
      | None => None
      end
    else None
  end.
Lemma fdescLRH_eq x : fdescLRH x = lin3s15_lift.fdescLR x.
Proof.
  destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold fdescLRH, lin3s15_lift.fdescLR. rewrite mklmvSW2_eq.
  destruct (len2 LL); [|exact eq_refl]. destruct (mklmvS _) as [v|]; [|exact eq_refl]. rewrite try_fdescFH_eq. exact eq_refl.
Qed.
Definition fdescBlH (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvW2 c with
      | Some v => match try_fdescFH v c with
                  | Some (c1, [t; LRuns l]) => Some (((c1, []), t :: LRuns l :: ZL), 0%N)
                  | _ => None
                  end
      | None => None
      end
    else None
  | _ => None
  end.
Lemma fdescBlH_eq x : fdescBlH x = fdescBl x.
Proof.
  destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold fdescBlH, fdescBl. rewrite mklmvW2_eq.
  destruct Z; [|exact eq_refl]. destruct (len2 LL); [|exact eq_refl]. destruct (mklmv _) as [v|]; [|exact eq_refl].
  rewrite try_fdescFH_eq. exact eq_refl.
Qed.
Definition fd300H : lsmac := orF fdescLRH fdescBlH.
Lemma fd300H_eq x : fd300H x = orF lin3s15_lift.fdescLR fdescBl x.
Proof. unfold fd300H. apply orF_ext; [apply fdescLRH_eq|apply fdescBlH_eq]. Qed.
Definition e300H : lsmac := fo fd300H.
Lemma e300H_eq x : e300H x = ent 64 300 x.
Proof. change (ent 64 300 x) with (fo (orF lin3s15_lift.fdescLR fdescBl) x). apply fo_ext, fd300H_eq. Qed.
Lemma e300H_sound : LSound e300H.
Proof. intros x y k H. rewrite e300H_eq in H. exact (proj1 (ent_FM 64 300) _ _ _ H). Qed.
