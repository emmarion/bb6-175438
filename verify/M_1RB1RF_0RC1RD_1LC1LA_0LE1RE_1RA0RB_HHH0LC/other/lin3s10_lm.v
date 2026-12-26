From BusyCoq Require BB62 Helper.
From L3 Require lin3b2_shift lin3b2_walk lin3c3_marker lin3d28_dd lin3d32_dd lin3e0_fastphi lin3e1b_fastphi2 lin3e1b_sim8 lin3e1b_sim9 lin3m2_rcfg lin3m3_beven lin3m3_ovf lin3m3_reent lin3r3_junc lin3r3_macro lin3r4_loc lin3r4_win lin3s2_train lin3s3_contact lin3s3_fdesc lin3s3_ret lin3s3_vdesc lin3s4_aend lin3s4_contact0 lin3s4_guard lin3s4_iter lin3s4_traing lin3s5_chain lin3s5_child lin3s5_resume lin3s5_vdesc lin3s6_dd lin3s6_death lin3s6_guard lin3s6_kd lin3s8_absorb lin3s9_chain lin3s9_child lin3s9_fdb lin3s9_flev lin3s9_uo.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s10_phi lin3s10_core.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Record lmv := LMV {
  vn : N; vL0 : list run; vDg : list nat; vT : tailT; vR : list run;
  vX : list rt;
  vdec : option (fam * N);
  vphi : option (list nat * tailT);
  vP : nat;
  vmem : bool }.
Definition phiOpt (d : option (fam * N)) : option (list nat * tailT) :=
  match d with
  | Some (Fm, s) => if (famOKb Fm && N.leb s (lin3e0_fastphi.maxSNW Fm))%bool then Some (phiFNC Fm s) else None
  | None => None
  end.
Definition phiv (o : option (list nat * tailT)) (Fm : fam) (s : N) : list nat * tailT :=
  match o with Some ps => ps | None => phiFNC Fm s end.
Lemma phiv_eq Fm s : phiv (phiOpt (Some (Fm, s))) Fm s = lin3e1b_fastphi2.phiFNW2 Fm s.
Proof. unfold phiv, phiOpt. destruct (_ && _)%bool; apply phiFNC_eq. Qed.
Definition mkv (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (R' : list run) : lmv :=
  let dec := decodeW Dg T in
  let P := lin3s2_train.memP Dg in
  LMV n L0 Dg T R' (enc Dg) dec (phiOpt dec) P (lin3s9_uo.memOKQ P Dg).
Definition mklmv (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkv n L0 Dg T R')
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmv_inv c v : mklmv c = Some v -> exists LL RR n L0 Dg T R',
  c = (C, LL, S1, RR) /\ left_split LL = Some (n, L0) /\ parse7 RR = Some (Dg, T) /\
  strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR = Some R' /\ v = mkv n L0 Dg T R'.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [mklmv]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|] eqn:E2; [|discriminate].
  destruct (strip _ RR) as [R'|] eqn:E3; [|discriminate].
  intro H. injection H as <-. do 7 eexists. repeat split; eassumption || reflexivity.
Qed.
Theorem mklmv_den c v : mklmv c = Some v ->
  denote c = cfgR (den (vL0 v) 0inf) (N.to_nat (vn v)) (vX v) (tc (vT v) *> den (vR v) 0inf) /\
  denote (lm_out (vL0 v) (vn v) (vX v) (vT v) (vR v)) = denote c.
Proof.
  intro H. destruct (mklmv_inv _ _ H) as (LL & RR & n & L0 & Dg & T & R' & -> & E1 & E2 & E3 & ->).
  cbn [mkv vL0 vn vX vT vR]. pose proof (lm_in LL RR n L0 (enc Dg) T R' E1 E3) as E. split; [exact E|].
  rewrite lm_out_den, E. reflexivity.
Qed.
Ltac lmopen H :=
  let LL := fresh "LL" in let RR := fresh "RR" in let n := fresh "n" in let L0 := fresh "L0" in
  let Dg := fresh "Dg" in let T := fresh "T" in let R' := fresh "R'" in
  let E1 := fresh "E1" in let E2 := fresh "E2" in let E3 := fresh "E3" in
  destruct (mklmv_inv _ _ H) as (LL & RR & n & L0 & Dg & T & R' & -> & E1 & E2 & E3 & ->); clear H.
Ltac lmred := cbv beta iota zeta delta [mkv vn vL0 vDg vT vR vX vdec vphi vP vmem].
Ltac lmrw := repeat match goal with
  | E : left_split _ = _ |- _ => rewrite E; lmred
  | E : parse7 _ = _ |- _ => rewrite E; lmred
  | E : strip _ _ = _ |- _ => rewrite E; lmred
  end.
Ltac lmfast := rewrite ?lin3s9_uo.memOKQ_eq, ?lin3s9_uo.UoQ_eq, ?lin3e0_fastphi.LpF_eq, ?phiONC_eq, ?phiENC_eq,
  ?phiFNC_eq.
Definition try_vdesc_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | [] =>
    match vdec v with
    | Some (FVO P1, s0) =>
      if ((2 <=? P1)%nat && (s0 <=? lin3e0_fastphi.maxSNW (FVO P1))%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) (FVO P1) s0)) &&
          tail_eqb (vT v) (snd (phiv (vphi v) (FVO P1) s0)))%bool
      then
        let K := lin3s3_vdesc.vKN lin3s3_vdesc.vfin (P1 - 2) ++ [2%N; (6 + 3 * s0 + vn v)%N] in
        Some (lm_out (lin3s3_ret.stackN K ++ vL0 v) 2 lin3s3_vdesc.XVfin lin3s3_vdesc.TVfin [], (s0 + 1)%N)
      else None
    | _ => None
    end
  | _ => None
  end.
Lemma try_vdesc_v_eq c v : mklmv c = Some v -> try_vdesc_v v c = lin3s3_vdesc.try_vdesc c.
Proof.
  intro H. lmopen H. unfold try_vdesc_v, lin3s3_vdesc.try_vdesc. lmred. lmrw.
  destruct R' as [|r R']; [|reflexivity].
  destruct (decodeW Dg T) as [[[P T'|P T'|P|P] s]|]; try reflexivity.
  rewrite phiv_eq, lin3e0_fastphi.maxSNW_eq. reflexivity.
Qed.
Lemma phiON_W2 P s : lin3e1b_fastphi2.phiONW2 P s = phiON P s.
Proof.
  pose proof (lin3e1b_fastphi2.phiFNW2_eq (FO P t1) s) as E.
  cbn [lin3e1b_fastphi2.phiFNW2 phiFN] in E. congruence.
Qed.
Definition try_child10F_v (fs fu fc : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho)) &&
        (3 <=? Pb)%nat)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (rle_cells (WOvC Pb)) R1 with
      | Some ((S0, Gr) :: Rt) =>
        match lin3s9_child.childRun9 fs fu fc (Pb - 1) rho gbc with
        | Some (P', s', uf, inc, cE) =>
          let U := (lin3s9_uo.UoQ (Pb - 1) + lin3s6_kd.KdC (Pb - 1) + Z.of_nat uf)%Z in
          if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
            Some (lm_out (vL0 v) (inc + vn v) (enc (phiONC P' s')) t1
                    (pushn S0 (Z.to_N (Z.of_N Gr - Z.of_nat cE - U)) Rt), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end.
Lemma try_child10F_v_eq fs fu fc c v : mklmv c = Some v -> try_child10F_v fs fu fc v c = lin3s9_child.try_child10F fs fu fc c.
Proof.
  intro H. lmopen H. unfold try_child10F_v, lin3s9_child.try_child10F. lmred. lmrw.
  destruct (decodeW Dg T) as [[[P T'|P T'|P|P] s]|]; try reflexivity.
  rewrite phiv_eq. cbn [fst lin3e1b_fastphi2.phiFNW2]. lmfast.
  destruct (_ && _ && _ && _)%bool; [|reflexivity].
  destruct R' as [|[[] gbc] R1]; try reflexivity.
  rewrite WOvC_eq. destruct (strip (rle_cells (lin3m3_ovf.WOvN P)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  destruct (lin3s9_child.childRun9 _ _ _ _ _ _) as [[[[[P' s'] uf] inc] cE]|]; try reflexivity.
  rewrite phiONC_eq, phiON_W2. reflexivity.
Qed.
Definition try_bcovf_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho)) &&
        N.ltb rho (lin3e0_fastphi.LpF Pb))%bool then
    match lin3m3_ovf.blankfix (Some (vR v)) (usedOvC Pb rho) with
    | Some ((S0, G0) :: Rt) =>
      let u := usedOvC Pb rho in
      if (u <=? G0)%N then
        Some ((C, vL0 v, S1, (S0, 5 + 3 * rho + vn v)%N :: rle_cells (WOvC Pb) ++ pushn S0 (G0 - u) Rt), 0%N)
      else None
    | _ => None
    end
    else None
  | _ => None
  end.
Lemma try_bcovf_v_eq c v : mklmv c = Some v -> try_bcovf_v v c = lin3m3_ovf.try_bcovf c.
Proof.
  intro H. lmopen H. unfold try_bcovf_v, lin3m3_ovf.try_bcovf. lmred. lmrw.
  destruct (decodeW Dg T) as [[[P T'|P T'|P|P] s]|]; try reflexivity.
  rewrite phiv_eq. cbn [fst lin3e1b_fastphi2.phiFNW2]. rewrite WOvC_eq, !usedOvC_eq. reflexivity.
Qed.
Definition try_reent_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if (vn v =? 2)%N then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: (S1, a) :: (S0, H0) :: (S1, b) :: (S0, H1) :: Rt =>
      if (N.eqb a 6 && N.eqb b 6)%bool then
      match lin3m3_reent.reentChk P G H0 H1 with
      | Some (e, st) =>
        Some (lm_out (lin3s2_train.stkR [Z.to_N (lin3m3_reent.mReN P (vDg v) e H0)] (vL0 v)) 2
                (enc (phiONC (S P) (2 * lin3e0_fastphi.LpF (S P) - 2))) t1
                (pushn S0 (Z.to_N (lin3s9_uo.UoQ (S P) + st)) Rt), 0%N)
      | None => None
      end
      else None
    | _ => None
    end
    else None
  else None.
Lemma try_reent_v_eq c v : mklmv c = Some v -> try_reent_v v c = lin3m3_reent.try_reent c.
Proof.
  intro H. lmopen H. unfold try_reent_v, lin3m3_reent.try_reent. lmred. lmrw. lmfast.
  reflexivity.
Qed.
Definition try_beven_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  let P := vP v in
  if (vmem v && tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: (S1, m6) :: (S0, H') :: Rt =>
    if N.eqb m6 6 then
    match lin3m3_beven.bevenChk P G H' with
    | Some (e', st) =>
      Some ((C, vL0 v, S1, lin3m3_beven.deathRunsL (lin3m3_beven.mshedBN P (vn v))
                             (Z.to_N (lin3m3_beven.mmemZ (P - 1) e') :: lin3m2_rcfg.MdeathN (P - 1) 2)
                             (Z.to_N (st - lin3m2_rcfg.KdF (P - 1))) Rt), 0%N)
    | None => None
    end
    else None
  | _ => None
  end
  else None.
Lemma try_beven_v_eq c v : mklmv c = Some v -> try_beven_v v c = lin3m3_beven.try_beven c.
Proof. intro H. lmopen H. unfold try_beven_v, lin3m3_beven.try_beven. lmred. lmrw. lmfast. reflexivity. Qed.
Definition wordShort_v (v : lmv) : bool := lin3s4_guard.rshort 64 (vR v).
Lemma wordShort_v_eq c v : mklmv c = Some v -> wordShort_v v = lin3s4_guard.wordShort c.
Proof. intro H. lmopen H. unfold wordShort_v, lin3s4_guard.wordShort. lmred. lmrw. reflexivity. Qed.
Definition try_chain9F_v (fu fc fuel : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if tail_eqb (vT v) tE then
  match vdec v with
  | Some (Fm, sm) =>
    if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
        list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool then
      match chainLoop9C fu fc fuel Fm sm (anaCC Fm sm) (vn v) (vR v) 0 with
      | (F', s', n', R', O) => None
      | (F', s', n', R', S _) => let PS := phiFNC F' s' in Some (lm_out (vL0 v) n' (enc (fst PS)) (snd PS) R', 0%N)
      end
    else None
  | None => None
  end
  else None.
Lemma try_chain9F_v_eq fu fc fuel c v : mklmv c = Some v -> try_chain9F_v fu fc fuel v c = lin3s9_chain.try_chain9F fu fc fuel c.
Proof.
  intro H. lmopen H. unfold try_chain9F_v, lin3s9_chain.try_chain9F. lmred. lmrw.
  destruct (tail_eqb T tE); [|reflexivity].
  destruct (decodeW Dg T) as [[Fx s]|]; [|reflexivity]. rewrite phiv_eq.
  destruct (_ && _)%bool; [|reflexivity]. rewrite anaCC_eq, chainLoop9C_eq.
  destruct (lin3s9_chain.chainLoop9 _ _ _ _ _ _ _ _ _) as [[[[F' s'] n'] R''] [|st]]; [reflexivity|].
  rewrite phiFNC_eq. reflexivity.
Qed.
Definition try_chain9V_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if wordShort_v v then try_chain9F_v lin3s5_chain.fuH lin3s5_chain.fuR lin3s5_chain.fuK v c else None.
Lemma try_chain9V_v_eq c v : mklmv c = Some v -> try_chain9V_v v c = lin3s9_chain.try_chain9V c.
Proof.
  intro H. unfold try_chain9V_v, lin3s9_chain.try_chain9V, lin3s4_guard.guardedW, lin3s9_chain.try_chain9.
  rewrite (wordShort_v_eq c v H), (try_chain9F_v_eq _ _ _ c v H). reflexivity.
Qed.
Definition death_quick_v (v : lmv) : bool :=
  match vR v with
  | (S0, G) :: _ => negb (Z.leb (Z.shiftl 1 (Z.of_nat (2 * vP v))) (Z.of_N G - lin3s9_uo.UoQ (vP v)))
  | _ => true
  end.
Lemma death_quick_v_eq c v : mklmv c = Some v -> death_quick_v v = lin3s6_death.death_quick c.
Proof. intro H. lmopen H. unfold death_quick_v, lin3s6_death.death_quick. lmred. lmrw. lmfast. reflexivity. Qed.
Definition try_deathK_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  let P := vP v in
  if (vmem v && tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt =>
    let y := (Z.of_N G - lin3s9_uo.UoQ P)%Z in
    let KdP := lin3s6_kd.KdC P in
    if Z.leb KdP y then Some ((C, vL0 v, S1, lin3m2_rcfg.deathRuns y KdP (vn v) P Rt), 0%N) else None
  | _ => None
  end
  else None.
Lemma try_deathK_v_eq c v : mklmv c = Some v -> try_deathK_v v c = lin3s6_kd.try_deathK c.
Proof. intro H. lmopen H. unfold try_deathK_v, lin3s6_kd.try_deathK. lmred. lmrw. lmfast. reflexivity. Qed.
Definition try_death3_v (v : lmv) (c : rcfg) : option (rcfg * N) := if death_quick_v v then None else try_deathK_v v c.
Lemma try_death3_v_eq c v : mklmv c = Some v -> try_death3_v v c = lin3s6_kd.try_death3 c.
Proof.
  intro H. unfold try_death3_v, lin3s6_kd.try_death3. rewrite (death_quick_v_eq c v H), (try_deathK_v_eq c v H).
  reflexivity.
Qed.
Definition try_aend4_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let q0 := (lin3m2_rcfg.nmk Rt - 1)%nat in
      match lin3s4_aend.hcm q0 Rt with
      | Some ((S0, Gd) :: Rr) =>
        match lin3d32_dd.aendChk P ((Z.of_N G - lin3s9_uo.UoQ P) + lin3m2_rcfg.c1F P)%Z q0 2 with
        | Some (wb, _, u) =>
          if (N.of_nat (4 + u) <=? Gd)%N then
            let XB := (2 :: dg wb ++ [0])%nat in
            Some (lm_out (vL0 v) (lin3m2_rcfg.nBN (vDg v) XB G q0 u) (enc XB) tE (pushn S0 (Gd - N.of_nat (4 + u)) Rr), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  else None.
Lemma try_aend4_v_eq c v : mklmv c = Some v -> try_aend4_v v c = lin3s4_aend.try_aend4 c.
Proof.
  intro H. lmopen H. unfold try_aend4_v, lin3s4_aend.try_aend4. lmred. lmrw. lmfast.
  reflexivity.
Qed.
Definition try_train_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let '(T', U, Cc, W) := lin3s2_train.konst P in
      let '(e', acc, R') := lin3s2_train.twalk T' U Cc W (Z.of_N G - U) Rt [] in
      match acc with
      | [] => None
      | _ => Some (lm_out (lin3s2_train.stkR acc (vL0 v)) 2 (vX v) t1 (pushn S0 (Z.to_N (U + e')) R'), 0%N)
      end
    | _ => None
    end
    else None
  else None.
Lemma try_train_v_eq c v : mklmv c = Some v -> try_train_v v c = lin3s2_train.try_train c.
Proof.
  intro H. lmopen H. unfold try_train_v, lin3s2_train.try_train. lmred. lmrw. lmfast.
  reflexivity.
Qed.
Definition try_traing_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let '(T', U, Cc, W) := lin3s2_train.konst P in
      let '(e', acc, R', ng) := lin3s4_traing.twalk2 P T' U Cc W (Z.of_N G - U) Rt [] 0 in
      match ng with
      | O => None
      | _ => Some (lm_out (lin3s2_train.stkR acc (vL0 v)) 2 (vX v) t1 (pushn S0 (Z.to_N (U + e')) R'), 0%N)
      end
    | _ => None
    end
    else None
  else None.
Lemma try_traing_v_eq c v : mklmv c = Some v -> try_traing_v v c = lin3s4_traing.try_traing c.
Proof.
  intro H. lmopen H. unfold try_traing_v, lin3s4_traing.try_traing. lmred. lmrw. lmfast.
  reflexivity.
Qed.
Definition try_fdescB_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | [] =>
    match vdec v with
    | Some (FO q0 Tq, s0) =>
      if ((2 <=? q0)%nat && (s0 <=? 2 * lin3e0_fastphi.LpF q0)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q0 Tq) s0)))%bool then
        Some (lm_out (lin3s3_ret.stackN (lin3s9_fdb.dtrainN q0 ++ [2%N; (6 + 3 * s0 + vn v)%N]) ++ vL0 v) 2%N
                (enc (lin3s3_fdesc.phiOF 1 8%N)) (vT v) [], 0%N)
      else None
    | _ => None
    end
  | _ => None
  end
  else None.
Lemma try_fdescB_v_eq c v : mklmv c = Some v -> try_fdescB_v v c = lin3s9_fdb.try_fdescB c.
Proof.
  intro H. lmopen H. unfold try_fdescB_v, lin3s9_fdb.try_fdescB. lmred. lmrw.
  destruct (_ || _)%bool; [|reflexivity].
  destruct R' as [|r R']; [|reflexivity].
  destruct (decodeW Dg T) as [[[P T'|P T'|P|P] s]|]; try reflexivity.
  rewrite phiv_eq. cbn [fst lin3e1b_fastphi2.phiFNW2]. reflexivity.
Qed.
Definition fdesc_out12_v (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * N) :=
  match vdec v with
  | Some (FO q Tq, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q Tq) s)))%bool then
      match fdesc11C q q (vT v) s (vn v) G [] with
      | (q', s', n', G', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (lin3s3_ret.stackN acc' ++ vL0 v) n' (enc (phiONC q' s')) (vT v)
                  (match Rt with Some Rr => pushn S0 G' Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Definition try_fdesc12_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt => fdesc_out12_v v G (Some Rt)
  | [] => fdesc_out12_v v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | _ => None
  end
  else None.
Lemma try_fdesc12_v_eq c v : mklmv c = Some v -> try_fdesc12_v v c = lin3s9_flev.try_fdesc12 c.
Proof.
  intro H. lmopen H. unfold try_fdesc12_v, lin3s9_flev.try_fdesc12. lmred. lmrw.
  destruct (_ || _)%bool; [|reflexivity].
  assert (K : forall G Rt, fdesc_out12_v (mkv n L0 Dg T R') G Rt = lin3s9_flev.fdesc_out12 n L0 Dg T G Rt).
  { intros G Rt. unfold fdesc_out12_v, lin3s9_flev.fdesc_out12. lmred.
    destruct (decodeW Dg T) as [[[P T'|P T'|P|P] s]|]; try reflexivity.
    rewrite phiv_eq. cbn [fst lin3e1b_fastphi2.phiFNW2]. unfold lin3s3_fdesc.phiOF.
    destruct (_ && _)%bool; [|reflexivity].
    rewrite fdesc11C_eq. destruct (lin3s9_flev.fdesc11 _ _ _ _ _ _ _) as [[[[q' s'] n'] G'] acc'].
    rewrite phiONC_eq. reflexivity. }
  destruct R' as [|[[] G] Rt]; rewrite ?K; reflexivity.
Qed.
Definition try_fdesc13_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match try_fdescB_v v c with Some r => Some r | None => try_fdesc12_v v c end.
Lemma try_fdesc13_v_eq c v : mklmv c = Some v -> try_fdesc13_v v c = lin3s9_flev.try_fdesc13 c.
Proof.
  intro H. unfold try_fdesc13_v, lin3s9_flev.try_fdesc13. rewrite (try_fdescB_v_eq c v H), (try_fdesc12_v_eq c v H).
  reflexivity.
Qed.
Definition try_contact_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | (S0, g) :: (S1, m) :: (S0, H) :: Rt =>
    if (N.eqb m 6 && N.leb g 8)%bool then
      match lin3c3_marker.mcontact (vX v) (vT v) (N.to_nat g) with
      | Some (Y, T', cc) =>
        if (N.of_nat cc <=? H)%N then Some (lm_out (vL0 v) (vn v + 3) Y T' (pushn S0 (H - N.of_nat cc) Rt), 0%N)
        else None
      | None => None
      end
    else None
  | _ => None
  end.
Lemma try_contact_v_eq c v : mklmv c = Some v -> try_contact_v v c = lin3s3_contact.try_contact c.
Proof. intro H. lmopen H. unfold try_contact_v, lin3s3_contact.try_contact. lmred. lmrw. reflexivity. Qed.
Definition try_contact0_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | (S1, m) :: (S0, H) :: Rt =>
    if N.eqb m 6 then
      match lin3c3_marker.mcontact (vX v) (vT v) 0 with
      | Some (Y, T', cc) =>
        if (N.of_nat cc <=? H)%N then Some (lm_out (vL0 v) (vn v + 3) Y T' (pushn S0 (H - N.of_nat cc) Rt), 0%N)
        else None
      | None => None
      end
    else None
  | _ => None
  end.
Lemma try_contact0_v_eq c v : mklmv c = Some v -> try_contact0_v v c = lin3s4_contact0.try_contact0 c.
Proof. intro H. lmopen H. unfold try_contact0_v, lin3s4_contact0.try_contact0. lmred. lmrw. reflexivity. Qed.
Definition try_iter_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | (S0, G) :: Rt =>
    match itlC lin3s4_iter.maxIter (vX v) (vT v) G 0 0 with
    | (Z, T', k, u) =>
      if Nat.leb 2 k then
        Some (lm_out (vL0 v) (vn v + 3 * N.of_nat k) Z T' (pushn S0 (G - N.of_nat u) Rt), N.of_nat k)
      else None
    end
  | _ => None
  end.
Lemma try_iter_v_eq c v : mklmv c = Some v -> try_iter_v v c = lin3s4_iter.try_iter c.
Proof. intro H. lmopen H. unfold try_iter_v, lin3s4_iter.try_iter. lmred. lmrw. destruct R' as [|[[] G] Rt]; rewrite ?itlC_eq; reflexivity. Qed.
Definition try_iterV_v (v : lmv) (c : rcfg) : option (rcfg * N) := if wordShort_v v then try_iter_v v c else None.
Lemma try_iterV_v_eq c v : mklmv c = Some v -> try_iterV_v v c = lin3s6_guard.try_iterV c.
Proof.
  intro H. unfold try_iterV_v, lin3s6_guard.try_iterV, lin3s4_guard.guardedW.
  rewrite (wordShort_v_eq c v H), (try_iter_v_eq c v H). reflexivity.
Qed.
Definition try_absorb8F_v (fu fuel : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (Fm, sm) =>
    if (famOKb Fm && N.leb sm (lin3e0_fastphi.maxSNW Fm))%bool then
    let PS := phiv (vphi v) Fm sm in
    if (list_nat_eqb (vDg v) (fst PS) && tail_eqb (vT v) (snd PS))%bool then
      match absorbLoop8C fu fuel Fm sm (anaAC Fm sm) (vn v) (vR v) 0 with
      | (F', s', n', R', O) => None
      | (F', s', n', R', S _) => let PS' := phiFNC F' s' in Some (lm_out (vL0 v) n' (enc (fst PS')) (snd PS') R', 0%N)
      end
    else None
    else None
  | None => None
  end.
Lemma try_absorb8F_v_eq fu fuel c v : mklmv c = Some v -> try_absorb8F_v fu fuel v c = lin3s8_absorb.try_absorb8F fu fuel c.
Proof.
  intro H. lmopen H. unfold try_absorb8F_v, lin3s8_absorb.try_absorb8F. lmred. lmrw.
  destruct (decodeW Dg T) as [[Fx s]|]; [|reflexivity]. rewrite phiv_eq.
  destruct (_ && _)%bool; [|reflexivity]. destruct (_ && _)%bool; [|reflexivity].
  rewrite anaAC_eq, absorbLoop8C_eq.
  destruct (lin3s8_absorb.absorbLoop8 _ _ _ _ _ _ _ _) as [[[[F' s'] n'] R''] [|st]]; [reflexivity|].
  rewrite phiFNC_eq. reflexivity.
Qed.
Definition try_jump9_v (v : lmv) : option (rcfg * N) :=
  if room_ok (vR v) then
  match vdec v with
  | Some (Fm, s) =>
    if (0 <? s)%N then if famOKb Fm then if (s <=? lin3e0_fastphi.maxSNW Fm)%N then
      let PS := phiv (vphi v) Fm s in
      if list_nat_eqb (vDg v) (fst PS) then if tail_eqb (vT v) (snd PS) then
        match choose8C Fm s (cellsP PS) (vR v) with
        | Some (k, PSk, u) =>
          if (k <=? s)%N then
            match rest_take (vR v) u with
            | Some R2 => Some (lm_out (vL0 v) (vn v + 3 * k) (enc (fst PSk)) (snd PSk) R2, lin3e1b_sim9.jcount9 Fm k)
            | None => None
            end
          else None
        | None => None
        end
      else None else None else None else None else None
  | None => None
  end
  else None.
Lemma try_jump9_v_eq n L0 Dg T R' X : try_jump9_v (mkv n L0 Dg T R') = lin3e1b_sim9.try_jump9 n L0 Dg X T R'.
Proof.
  unfold try_jump9_v, lin3e1b_sim9.try_jump9. lmred. destruct (room_ok R'); [|reflexivity].
  destruct (decodeW Dg T) as [[Fm s]|]; [|reflexivity]. rewrite phiv_eq.
  destruct (0 <? s)%N; [|reflexivity]. destruct (famOKb Fm); [|reflexivity].
  destruct (s <=? lin3e0_fastphi.maxSNW Fm)%N; [|reflexivity].
  destruct (list_nat_eqb Dg (fst (lin3e1b_fastphi2.phiFNW2 Fm s))); [|reflexivity].
  destruct (tail_eqb T (snd (lin3e1b_fastphi2.phiFNW2 Fm s))); [|reflexivity].
  rewrite choose8C_eq. reflexivity.
Qed.
Definition at_lm9_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match try_jump9_v v with
  | Some r => Some r
  | None => match try_round (vn v) (vL0 v) (vX v) (vT v) (vR v) with
            | Some r => Some r
            | None => lin3e1b_sim8.try_sweep (vn v) (vL0 v) (vX v) (vT v) (vR v)
            end
  end.
Lemma at_lm9_v_eq c v : mklmv c = Some v -> at_lm9_v v c = lin3e1b_sim9.at_lm9 c.
Proof.
  intro H. lmopen H. unfold at_lm9_v, lin3e1b_sim9.at_lm9. rewrite (try_jump9_v_eq n L0 Dg T R' (enc Dg)). lmred. lmrw.
  reflexivity.
Qed.
Definition move9_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match at_lm9_v v c with
  | Some r => Some r
  | None =>
    match lin3b2_walk.walk_move c with
    | Some r => Some r
    | None => if lin3b2_shift.is_wc c then macro c else
              match lin3b2_shift.shift c with Some r => Some r | None => macro c end
    end
  end.
Lemma move9_v_eq c v : mklmv c = Some v -> move9_v v c = lin3e1b_sim9.move9 c.
Proof. intro H. unfold move9_v, lin3e1b_sim9.move9. rewrite (at_lm9_v_eq c v H). reflexivity. Qed.
Definition resumeGuard_v (v : lmv) : bool :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    (tail_eqb (vT v) tE && Nat.leb 3 Pb && negb (list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho))))%bool
  | _ => false
  end.
Lemma resumeGuard_v_eq c v : mklmv c = Some v -> resumeGuard_v v = lin3s5_resume.resumeGuard c.
Proof.
  intro H. lmopen H. unfold resumeGuard_v, lin3s5_resume.resumeGuard. lmred. lmrw.
  destruct (decodeW Dg T) as [[[P T'|P T'|P|P] s]|]; try reflexivity.
  rewrite phiv_eq. cbn [fst lin3e1b_fastphi2.phiFNW2]. reflexivity.
Qed.
Definition try_resume1_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if resumeGuard_v v then
    lin3s5_resume.seqM (move9_v v) (lin3s5_resume.orM lin3m3_ovf.try_bcovf lin3s5_child.try_child2) c
  else None.
Lemma try_resume1_v_eq c v : mklmv c = Some v -> try_resume1_v v c = lin3s5_resume.try_resume1 c.
Proof.
  intro H. unfold try_resume1_v, lin3s5_resume.try_resume1, lin3s5_resume.seqM.
  rewrite (resumeGuard_v_eq c v H), (move9_v_eq c v H). reflexivity.
Qed.
Definition try_loc_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if (lin3r4_loc.chshape c &&
      match at_lm9_v v c with Some _ => true | None => match lin3b2_walk.walk_move c with Some _ => true | None => false end end)%bool
  then None else
  let '(lw, Lr) := lin3r4_loc.takeW lin3r4_loc.NRW LL in
  let '(rw, Rr) := lin3r4_loc.takeW lin3r4_loc.NRW RR in
  match lin3r4_loc.lsearch lin3r4_loc.LFUEL (q, lw, s, rw) 0 None with
  | Some (S n) =>
    match lin3r4_loc.wsteps (S n) (q, lw, s, rw) with
    | Some (q', lw', s', rw') => Some ((q', lin3r4_loc.pushL lw' Lr, s', lin3r4_loc.pushL rw' Rr), N.of_nat (S n))
    | None => None
    end
  | _ => None
  end.
Lemma try_loc_v_eq c v : mklmv c = Some v -> try_loc_v v c = lin3r4_loc.try_loc c.
Proof.
  intro H. pose proof (at_lm9_v_eq c v H) as E. destruct c as [[[q LL] s] RR].
  unfold try_loc_v, lin3r4_loc.try_loc. rewrite E. reflexivity.
Qed.
Definition vdesc_out_v (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * N) :=
  match vdec v with
  | Some (FVO q, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FVO q) s)) &&
        tail_eqb (vT v) (snd (phiv (vphi v) (FVO q) s)))%bool then
      match lin3s5_vdesc.vdescF q q s (vn v) G [] with
      | (q', s', n', G', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (lin3s3_ret.stackN acc' ++ vL0 v) n' (lin3s5_vdesc.XVF q' s') (lin3s5_vdesc.TVF q' s')
                  (match Rt with Some Rr => pushn S0 G' Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Definition try_vdesc2_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | [] => vdesc_out_v v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | (S0, G) :: Rt => vdesc_out_v v G (Some Rt)
  | _ => None
  end.
Lemma try_vdesc2_v_eq c v : mklmv c = Some v -> try_vdesc2_v v c = lin3s5_vdesc.try_vdesc2 c.
Proof.
  intro H. lmopen H. unfold try_vdesc2_v, lin3s5_vdesc.try_vdesc2. lmred. lmrw.
  assert (K : forall G Rt, vdesc_out_v (mkv n L0 Dg T R') G Rt = lin3s5_vdesc.vdesc_out n L0 Dg T G Rt).
  { intros G Rt. unfold vdesc_out_v, lin3s5_vdesc.vdesc_out. lmred.
    destruct (decodeW Dg T) as [[[P T'|P T'|P|P] s]|]; try reflexivity.
    rewrite phiv_eq, lin3e0_fastphi.LpF_eq. reflexivity. }
  destruct R' as [|[[] G] Rt]; rewrite ?K; reflexivity.
Qed.
Definition try_ddj_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if tail_eqb (vT v) t1 then
  match vR v with
  | (S0, g) :: (S1, a) :: (S0, b) :: (S1, d) :: (S0, H) :: Rt =>
    if (N.eqb g 2 && N.eqb a 12 && N.eqb b 1 && N.eqb d 2 && N.leb 4 H)%bool then
      match lin3d28_dd.ddcontact (vX v) with
      | Some Y => Some (lm_out (vL0 v) (vn v + 3) Y tE (pushn S0 (H - 4) Rt), 0%N)
      | None => None
      end
    else None
  | _ => None
  end
  else None.
Lemma try_ddj_v_eq c v : mklmv c = Some v -> try_ddj_v v c = lin3s6_dd.try_ddj c.
Proof.
  intro H. lmopen H. unfold try_ddj_v, lin3s6_dd.try_ddj. lmred. lmrw.
  destruct (tail_eqb T t1); [|reflexivity]. reflexivity.
Qed.
Definition try_junc_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vDg v with
  | 2 :: Ds =>
    match lin3r3_macro.findW (lin3r3_macro.jtab (vT v)) (vR v) with
    | Some (W, Te, R'') =>
      match lin3r3_macro.jtry lin3r3_macro.JTRIES Ds 7 (vT v) (lin3r3_macro.rcells W) Te with
      | Some (U, _, (K, Ld', T', z, k)) =>
        match rest_take R'' (N.of_nat (K * lin3r3_junc.ZR)) with
        | Some R3 => Some (lm_out (vL0 v) (vn v + N.of_nat (3 * K)) (enc (2 :: U ++ Ld')) T' (pushn S0 (N.of_nat z) R3), k)
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end%nat.
Lemma try_junc_v_eq c v : mklmv c = Some v -> try_junc_v v c = lin3r3_macro.try_junc c.
Proof. intro H. lmopen H. unfold try_junc_v, lin3r3_macro.try_junc. lmred. lmrw. reflexivity. Qed.
Definition try_win_v (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vDg v with
  | 2 :: Ds =>
    match lin3r4_win.wordW lin3r4_win.WRUNS (vR v) with
    | Some W =>
      if lin3r4_win.wguard W (vDg v) (vT v) then
      match strip W (vR v) with
      | Some R'' =>
        match lin3r4_win.wtry lin3r3_macro.JTRIES Ds 7 (vT v) (lin3r3_macro.rcells W) with
        | Some (U, _, (K, Ld', T', z, k)) =>
          match rest_take R'' (N.of_nat (K * lin3r3_junc.ZR)) with
          | Some R3 => Some (lm_out (vL0 v) (vn v + N.of_nat (3 * K)) (enc (2 :: U ++ Ld')) T' (pushn S0 (N.of_nat z) R3), k)
          | None => None
          end
        | None => None
        end
      | None => None
      end
      else None
    | None => None
    end
  | _ => None
  end%nat.
Lemma try_win_v_eq c v : mklmv c = Some v -> try_win_v v c = lin3r4_win.try_win c.
Proof. intro H. lmopen H. unfold try_win_v, lin3r4_win.try_win. lmred. lmrw. reflexivity. Qed.
