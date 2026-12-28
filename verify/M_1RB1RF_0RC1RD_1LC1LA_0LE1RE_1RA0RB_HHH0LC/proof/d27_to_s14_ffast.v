(* 19 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim c1_to_s8_bor c3_to_d16_seeds d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb
 d27_to_d36_late e0_to_e0_fastphi e12_to_e12_place e1b_to_e1b_sim8 m3_to_s6_dd r2_to_r6_sym r3_junc_to_junc r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3d42_bend.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death.
Local Open Scope nat_scope.
Lemma dstk_app42 A B : dstk (A ++ B) = dstk B ++ dstk A.
Proof.
  induction A as [|a A IH]; cbn [app dstk]; [rewrite app_nil_r; reflexivity|].
  rewrite IH, app_assoc. reflexivity.
Qed.
Definition mshedB (P n : nat) : nat := 3 + (3 * (2 * Lp P - 2) + n).
Lemma life_shed p l0 n G r : 1 <= p ->
  (0 <= Z.of_nat G - Uout (S (S p)) - Kturn (S p) + Uout (S p))%Z ->
  exists G2, Z.of_nat G2 = (Z.of_nat G - Uout (S (S p)) - Kturn (S p) + Uout (S p))%Z /\
    cfgR l0 n (enc (phiO (S (S p)) (2 * Lp (S (S p)) - 2))) (tc t1 *> [S0]^^G *> r) -[tm]->+
    cfgR (ls l0 (dstk [mshedB (S (S p)) n])) 2 (enc (phiO (S p) (2 * Lp (S p) - 2))) (tc t1 *> [S0]^^G2 *> r).
Proof.
  intros Hp HG.
  destruct (life_drop t1 (S p) l0 n G r (or_intror eq_refl) ltac:(lia) HG) as (G2 & EG & Hdrop).
  rewrite lin3d26_debris.shed_base_ls in Hdrop. exists G2. split; assumption.
Qed.
End lin3d42_bend.

Module lin3m3_beven.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d25_window lin3d26_debris lin3d27_death lin3d42_bend
 lin3d44_partial lin3s2_train.
Theorem beven_end p l0 n G H' R : (1 <= p)%nat ->
  (0 <= Z.of_nat G - Uout (S (S p)) - Kturn (S p) + Uout (S p))%Z ->
  TrainOK (S p) (Z.of_nat G - Uout (S (S p)) - Kturn (S p)) [H'] ->
  (Kd (S p) <= stepm (S p) (Z.of_nat G - Uout (S (S p)) - Kturn (S p)) H')%Z ->
  cfgR l0 n (enc (phiO (S (S p)) (2 * Lp (S (S p)) - 2))) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H' *> R) -[tm]->+
  l0 {{C}}> [S1;S0] *> rs (repeat Tp (S (mshedB (S (S p)) n)))
    ([S0] *> trainR (map S (mmem (S p) (Z.of_nat G - Uout (S (S p)) - Kturn (S p)) :: Mdeath (S p) 2))
       (mk6 *> rs (tl0 (repeat Tp 7))
          (Ddeath *> [S0]^^(Z.to_nat (stepm (S p) (Z.of_nat G - Uout (S (S p)) - Kturn (S p)) H' - Kd (S p))) *> R))).
Proof.
  intros Hp Hroom HT HKd.
  set (e' := (Z.of_nat G - Uout (S (S p)) - Kturn (S p))%Z) in *.
  destruct (life_shed p l0 n G (mk6 *> [S0]^^H' *> R) Hp Hroom) as (G2 & HG2 & R3).
  assert (EG2 : G2 = Z.to_nat (Uout (S p) + e')) by (unfold e'; lia). subst G2.
  destruct HT as (Hc & Hev & Hh & _).
  pose proof (lin3s2_train.comp1 (S p) (ls l0 (dstk [mshedB (S (S p)) n])) e' H' R ltac:(lia) Hc Hev
                ltac:(unfold e' in *; lia) Hh) as R4.
  change [2; 3 + mmem (S p) e'] with (dstk [mmem (S p) e']) in R4.
  rewrite <- ls_app', <- dstk_app42 in R4. cbn [app] in R4.
  set (h' := Z.to_nat (Uout (S p) + stepm (S p) e' H')) in R4.
  pose proof (lin3m1_shed.death_walk (S p) l0 [] [] [mshedB (S (S p)) n; mmem (S p) e'] 2 h' R ltac:(lia)
                (Forall_nil _) ltac:(unfold h'; lia)) as R5.
  cbn [app ls] in R5. unfold fresh in R5.
  replace (Z.to_nat (Z.of_nat h' - Uout (S p) - Kd (S p))) with (Z.to_nat (stepm (S p) e' H' - Kd (S p))) in R5
    by (unfold h'; f_equal; lia).
  unfold lin3m1_shed.wlist in R5. cbn [app hd tl] in R5.
  eapply progress_trans; [exact R3|]. eapply progress_trans; [exact R4|]. exact R5.
Qed.
Definition mmemZ (P : nat) (e : Z) : Z := (pw2 P - lin3d39_inst.cAN P - 3 * e - 1)%Z.
Lemma mmemZ_eq P e : (1 <= P)%nat -> Z.to_nat (mmemZ P e) = mmem P e.
Proof. intro HP. unfold mmemZ, mmem. rewrite pw2_eq, <- (lin3d39_inst.cAN_eq P HP). reflexivity. Qed.
Definition bevenChk (P : nat) (G H' : N) : option (Z * Z) :=
  let p1 := (P - 1)%nat in
  let e' := (Z.of_N G - UoN P - lin3m2_rcfg.KturnF p1)%Z in
  let st := stepZ (UoN p1) (lin3d39_inst.cAN p1) (pw2 p1) e' H' in
  if (Nat.leb 3 P && Z.leb 0 (e' + UoN p1) && Z.leb e' (- TN p1) && Z.even e' && Z.leb 0 (st + UoN p1) &&
      Z.leb (lin3m2_rcfg.KdF p1) st)%bool
  then Some (e', st) else None.
End lin3m3_beven.

Module lin3s4_iter.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump.
Fixpoint itl (fuel : nat) (X : list rt) (T : tailT) (G : N) (k u : nat) : list rt * tailT * nat * nat :=
  match fuel with
  | O => (X, T, k, u)
  | S f =>
    match roundT X T with
    | Some (Y, T', c) =>
      if N.leb (N.of_nat (u + c)) G then
        match (if (Nat.ltb k 4 || Nat.eqb (Nat.modulo k 32) 0)%bool then lin3m3_chain.canonF Y T' else None) with
        | Some _ => (Y, T', S k, u + c)
        | None => itl f Y T' G (S k) (u + c)
        end
      else (X, T, k, u)
    | None => (X, T, k, u)
    end
  end.
Lemma itl_spec fuel : forall X T G k u X' T' k' u', itl fuel X T G k u = (X', T', k', u') ->
  (u' <= N.to_nat G \/ u' = u) /\
  exists j uj, k' = k + j /\ u' = u + uj /\ iterC j X T = Some (X', T', uj).
Proof.
  induction fuel as [|f IH]; intros X T G k u X' T' k' u' H; cbn [itl] in H.
  - injection H as <- <- <- <-. split; [right; reflexivity|]. exists 0%nat, 0%nat. repeat split; lia.
  - destruct (roundT X T) as [[[Y T1] c]|] eqn:ER;
      [|injection H as <- <- <- <-; split; [right; reflexivity|]; exists 0%nat, 0%nat; repeat split; lia].
    destruct (N.leb_spec (N.of_nat (u + c)) G) as [HG|HG];
      [|injection H as <- <- <- <-; split; [right; reflexivity|]; exists 0%nat, 0%nat; repeat split; lia].
    destruct (if (Nat.ltb k 4 || Nat.eqb (Nat.modulo k 32) 0)%bool then lin3m3_chain.canonF Y T1 else None) as [?|].
    + injection H as <- <- <- <-. split; [left; lia|]. exists 1%nat, c. repeat split; try lia.
      cbn [iterC]. rewrite ER. rewrite Nat.add_0_r. reflexivity.
    + destruct (IH _ _ _ _ _ _ _ _ _ H) as [Hu (j & uj & Ek & Eu & HI)].
      split; [destruct Hu; [left; exact H0|left; lia]|].
      exists (S j), (c + uj). repeat split; try lia.
      cbn [iterC]. rewrite ER, HI. reflexivity.
Qed.
Definition maxIter : nat := 20000.
End lin3s4_iter.

Module lin3s9_flev.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_fdesc lin3s9_fresh.
Local Open Scope N_scope.
Definition cF (q p : nat) : N :=
  if snd (rnd (blkN p (LpN p - (2 + N.of_nat (q - 1 - p))))) then 4 else 0.
Theorem flevel6_fast q T s G p : (T = tE \/ T = t1) -> findp 64 1 q = Some p ->
  lin3s6_fdesc.flevel6 q T s G =
  (let b := lin3s5_vdesc.usedWQ (FO q T) s s + cF q p in if b <=? G then Some b else None).
Proof.
  intros HT Hp. destruct (findp_spec 64 1 q p Hp) as (Hp1 & Hpq & HL).
  unfold lin3s6_fdesc.flevel6.
  destruct (round_fresh (q - 1) T HT ltac:(lia)) as (Y & T' & ER). rewrite ER, usedEnd0.
  assert (Eq1 : (q - 1)%nat = ((q - 1 - p) + p)%nat) by lia.
  pose proof (blk_top (q - 1 - p) p 2 ltac:(lia)) as EC. rewrite <- Eq1 in EC.
  rewrite EC, rnd_top_end. unfold cF.
  destruct (snd (rnd (blkN p (LpN p - (2 + N.of_nat (q - 1 - p)))))); cbv zeta;
    [replace (lin3s5_vdesc.usedWQ (FO q T) s s + N.of_nat 0 + N.of_nat 4) with (lin3s5_vdesc.usedWQ (FO q T) s s + 4) by lia
    |replace (lin3s5_vdesc.usedWQ (FO q T) s s + N.of_nat 0 + N.of_nat 0) with (lin3s5_vdesc.usedWQ (FO q T) s s + 0) by lia];
    reflexivity.
Qed.
Definition try_fdesc13 (c : rcfg) : option (rcfg * N) :=
  match lin3s9_fdb.try_fdescB c with Some r => Some r | None => try_fdesc c end.
Theorem try_fdesc13_sound c c' k : try_fdesc13 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  unfold try_fdesc13. destruct (lin3s9_fdb.try_fdescB c) as [r|] eqn:E.
  - intro H. injection H as H. subst r. exact (lin3s9_fdb.try_fdescB_sound c c' k E).
  - apply try_fdesc_sound.
Qed.
End lin3s9_flev.

Module lin3s10_core.
Import lin3t_round lin3k_phi lin3b1_jump.
Definition WOvC (Pb : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (lin3e1b_fastphi2.blkW2 Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat])).
Lemma WOvC_eq Pb : WOvC Pb = lin3m3_ovf.WOvN Pb.
Proof. unfold WOvC, lin3m3_ovf.WOvN. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast. reflexivity. Qed.
Definition cellsFNC (Fm : fam) (s : N) : nat := (rl (enc (fst (lin3e1b_fastphi2.phiFNW2 Fm s))) + tlen (snd (lin3e1b_fastphi2.phiFNW2 Fm s)))%nat.
Lemma cellsFNC_eq Fm s : cellsFNC Fm s = cellsFN Fm s.
Proof. unfold cellsFNC, cellsFN. rewrite lin3e1b_fastphi2.phiFNW2_eq. reflexivity. Qed.
Definition usedFNC (Fm : fam) (s k : N) : N := (3 * k + N.of_nat (cellsFNC Fm (s - k)) - N.of_nat (cellsFNC Fm s))%N.
Lemma usedFNC_eq Fm s k : usedFNC Fm s k = usedFN Fm s k.
Proof. unfold usedFNC, usedFN. rewrite !cellsFNC_eq. reflexivity. Qed.
End lin3s10_core.

Module lin3s10_lm.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s10_core.
Record lmv := LMV {
  vn : N; vL0 : list run; vDg : list nat; vT : tailT; vR : list run;
  vX : list rt;
  vdec : option (fam * N);
  vphi : option (list nat * tailT);
  vP : nat;
  vmem : bool }.
Definition phiOpt (d : option (fam * N)) : option (list nat * tailT) :=
  match d with
  | Some (Fm, s) => if (famOKb Fm && N.leb s (lin3e0_fastphi.maxSNW Fm))%bool then Some (lin3e1b_fastphi2.phiFNW2 Fm s) else None
  | None => None
  end.
Definition phiv (o : option (list nat * tailT)) (Fm : fam) (s : N) : list nat * tailT :=
  match o with Some ps => ps | None => lin3e1b_fastphi2.phiFNW2 Fm s end.
Lemma phiv_eq Fm s : phiv (phiOpt (Some (Fm, s))) Fm s = lin3e1b_fastphi2.phiFNW2 Fm s.
Proof. unfold phiv, phiOpt. destruct (_ && _)%bool; reflexivity. Qed.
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
Definition try_child10F_v (fs fu fc : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho)) &&
        (3 <=? Pb)%nat)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (rle_cells (WOvC Pb)) R1 with
      | Some ((S0, Gr) :: Rt) =>
        match lin3s8_bor.childRun8 fs fu fc (Pb - 1) rho gbc with
        | Some (P', s', uf, inc, cE) =>
          let U := (lin3s9_uo.UoQ (Pb - 1) + lin3s6_kd.KdC (Pb - 1) + Z.of_nat uf)%Z in
          if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
            Some (lm_out (vL0 v) (inc + vn v) (enc (lin3e1b_fastphi2.phiONW2 P' s')) t1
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
Lemma try_child10F_v_eq fs fu fc c v : mklmv c = Some v -> try_child10F_v fs fu fc v c = lin3s6_kd.try_child9F fs fu fc c.
Proof.
  intro H. lmopen H. unfold try_child10F_v, lin3s6_kd.try_child9F. lmred. lmrw.
  destruct (decodeW Dg T) as [[[P T'|P T'|P|P] s]|]; try reflexivity.
  rewrite phiv_eq. cbn [fst lin3e1b_fastphi2.phiFNW2]. rewrite ?lin3s9_uo.UoQ_eq, ?lin3e0_fastphi.LpF_eq.
  destruct (_ && _ && _ && _)%bool; [|reflexivity].
  destruct R' as [|[[] gbc] R1]; try reflexivity.
  rewrite WOvC_eq. destruct (strip (rle_cells (lin3m3_ovf.WOvN P)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  destruct (lin3s8_bor.childRun8 _ _ _ _ _ _) as [[[[[P' s'] uf] inc] cE]|]; try reflexivity.
  rewrite lin3c1_cfast2.phiONW2_phiON. reflexivity.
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
Definition try_jump9_v (v : lmv) : option (rcfg * N) :=
  if room_ok (vR v) then
  match vdec v with
  | Some (Fm, s) =>
    if (0 <? s)%N then if famOKb Fm then if (s <=? lin3e0_fastphi.maxSNW Fm)%N then
      let PS := phiv (vphi v) Fm s in
      if list_nat_eqb (vDg v) (fst PS) then if tail_eqb (vT v) (snd PS) then
        match lin3e1b_sim8.choose8 Fm s (cellsP PS) (vR v) with
        | Some (k, PSk, u) =>
          if (k <=? s)%N then
            match rest_take (vR v) u with
            | Some R2 => Some (lm_out (vL0 v) (vn v + 3 * k) (enc (fst PSk)) (snd PSk) R2, k)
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
  reflexivity.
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
End lin3s10_lm.

Module lin3s13_konst.
Import lin3k_phi lin3b1_jump.
Local Open Scope nat_scope.
Definition SW13 (p : nat) : nat :=
  match lin3s9_fresh.findp 64 1 p with
  | Some p0 => (p - p0) + dsum (dg (blkN p0 (LpN p0 - (1 + N.of_nat (p - p0)))))
  | None => lin3m2_rcfg.SWF p
  end.
Lemma dsum_dgA j : dsum (dg (repeat pA j)) = j.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. lia. Qed.
Theorem SW13_eq p : SW13 p = lin3m2_rcfg.SWF p.
Proof.
  unfold SW13. destruct (lin3s9_fresh.findp 64 1 p) as [p0|] eqn:Hp; [|reflexivity].
  destruct (lin3s9_fresh.findp_spec 64 1 p p0 Hp) as (H1 & H2 & HL).
  unfold lin3m2_rcfg.SWF. rewrite blkFast_eq.
  pose proof (lin3s9_fresh.blk_top (p - p0) p0 1 ltac:(lia)) as E.
  replace (p - p0 + p0) with p in E by lia. rewrite E, dg_app, lin3d14_kappa.dsum_app, dsum_dgA.
  replace (1 + N.of_nat (p - p0))%N with (N.of_nat (p - p0) + 1)%N by lia. reflexivity.
Qed.
Local Open Scope Z_scope.
Definition TN13 (P : nat) : Z := 3 * Z.of_nat P + 2 + (Z.of_nat (SW13 P) - Z.of_nat P).
Lemma TN13_eq P : TN13 P = lin3d25_window.TN P.
Proof. unfold TN13, lin3d25_window.TN. rewrite SW13_eq. reflexivity. Qed.
Definition c1N13 (P : nat) : Z := 2 * Z.of_nat P + Z.of_nat (SW13 P) + 4.
Definition cAN13 (P : nat) : Z :=
  (2 + Z.of_nat (SW13 (S P)) - Z.of_nat (SW13 P)) - (c1N13 (S P) - 4 * c1N13 P + 4).
Lemma cAN13_eq P : cAN13 P = lin3d39_inst.cAN P.
Proof.
  unfold cAN13, c1N13, lin3d39_inst.cAN, lin3d39_inst.betaN, lin3d39_inst.c1N, lin3d25_window.dN.
  rewrite !SW13_eq. reflexivity.
Qed.
Definition KturnF13 (p : nat) : Z :=
  Z.shiftl 1 (Z.of_nat (2 * p + 3)) - (2 + Z.of_nat (SW13 (S p)) - Z.of_nat (SW13 p)).
Lemma KturnF13_eq p : KturnF13 p = lin3m2_rcfg.KturnF p.
Proof. unfold KturnF13, lin3m2_rcfg.KturnF. rewrite !SW13_eq. reflexivity. Qed.
Definition KdF13 (q : nat) : Z :=
  match q with
  | O => 0
  | S _ => 8 + lin3s6_kd.geoK q - 2 * (Z.of_nat q - 1) - Z.of_nat (SW13 q) + Z.of_nat (SW13 1)
  end.
Lemma KdF13_eq q : KdF13 q = lin3m2_rcfg.KdF q.
Proof.
  rewrite <- lin3s6_kd.KdC_eq. unfold KdF13, lin3s6_kd.KdC. destruct q; [reflexivity|].
  rewrite !SW13_eq, <- !lin3s6_kd.SWQ_eq. reflexivity.
Qed.
End lin3s13_konst.

Module lin3s2_ax.
Import lin3r_rules lin3b2_rle lin3b2_sim lin3d1_sim6 lin3d1_level2 lin3d38_level0 lin3s2_level0.
Definition AXcap : N := 2 ^ 100.
Definition AXloc : list run := preA ++ normM ((S0, gD + 4)%N :: rle_cells Dw).
Definition AXin : rcfg := (C, LL0, S1, AXloc ++ [(S0, AXcap)]).
Definition AXK : positive := 11970.
Definition AXout : rcfg := Eval vm_compute in fst (sim6 AXK AXin).
Lemma AXout_eq : fst (sim6 AXK AXin) = AXout.
Proof. vm_compute. reflexivity. Qed.
Theorem AX_frame r : exists t, denoteF AXin r -[tm]->> t / denoteF AXout r.
Proof.
  destruct (sim6 AXK AXin) as [c' n] eqn:E.
  pose proof AXout_eq as H. rewrite E in H. cbn [fst] in H. subst c'.
  destruct (sim6_sound AXK AXin AXout n E r) as (t & _ & Ht). exists t. exact Ht.
Qed.
Definition AXq := let '(q, _, _, _) := AXout in q.
Definition AXL := let '(_, l, _, _) := AXout in l.
Definition AXs := let '(_, _, s, _) := AXout in s.
Definition AXR := let '(_, _, _, r) := AXout in r.
Lemma AXout_split : AXout = (AXq, AXL, AXs, AXR).
Proof. reflexivity. Qed.
Lemma ntn_sub a b : (a <= b)%N -> N.to_nat a + N.to_nat (b - a) = N.to_nat b.
Proof. intro H. lia. Qed.
Definition try_AX (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    if runs_eqb LL LL0 then
    match strip AXloc RR with
    | Some ((S0, G) :: Rr) =>
      if (AXcap <=? G)%N then Some ((AXq, AXL, AXs, AXR ++ pushm S0 (G - AXcap) Rr), 0%N)
      else None
    | _ => None
    end
    else None
  | _ => None
  end.
Lemma AX_frame2 r : exists t, denoteF AXin r -[tm]->> t / denoteF (AXq, AXL, AXs, AXR) r.
Proof. rewrite <- AXout_split. apply AX_frame. Qed.
Lemma frame_apply (L0 Lc : list run) (cap : N) (q' : Q) (L' : list run) (s' : Sym) (R' : list run) G Rr :
  (forall r, exists t, denoteF (C, L0, S1, Lc ++ [(S0, cap)]) r -[tm]->> t / denoteF (q', L', s', R') r) ->
  (cap <= G)%N -> LB (denote (C, L0, S1, Lc ++ (S0, G) :: Rr)) (denote (q', L', s', R' ++ pushm S0 (G - cap) Rr)) 0.
Proof.
  intros HF HG. destruct (HF ([S0]^^(N.to_nat (G - cap)) *> den Rr 0inf)) as (t & H).
  rewrite !denoteF_eq in H. rewrite !denote_eq. exists t. split; [apply Nat.le_0_l|].
  rewrite !den_app, pushm_den. rewrite den_app in H. cbn [den] in H |- *.
  rewrite app_lpow_add, ntn_sub in H by exact HG. exact H.
Qed.
Lemma AX_run G Rr : (AXcap <= G)%N ->
  LB (denote (C, LL0, S1, AXloc ++ (S0, G) :: Rr)) (denote (AXq, AXL, AXs, AXR ++ pushm S0 (G - AXcap) Rr)) 0.
Proof. exact (frame_apply LL0 AXloc AXcap AXq AXL AXs AXR G Rr AX_frame2). Qed.
Theorem try_AX_sound c c' k : try_AX c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_AX]; try discriminate.
  destruct (runs_eqb LL LL0) eqn:EL; [|discriminate]. apply runs_eqb_eq in EL. subst LL.
  destruct (strip AXloc RR) as [[|[[] G] Rr]|] eqn:ES; try discriminate.
  destruct (N.leb_spec AXcap G) as [HG|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  apply strip_spec in ES. subst RR. exact (AX_run G Rr HG).
Qed.
End lin3s2_ax.

Module lin3s4_sweep3.
Import lin3r_rules lin3b2_rle lin3b2_sim.
Ltac st1 := eapply multistep_S; [first [eapply step_left; reflexivity | eapply step_right; reflexivity] | cbn].
Lemma start3 l r : l {{B}}> [0;1] *> r -[tm]->> 3 / ([1] *> l) {{B}}> [1] *> r.
Proof. cbn. do 3 st1. apply multistep_0. Qed.
Lemma trip l r : l {{B}}> [1;1;1] *> r -[tm]->> 3 / ([0;1;1] *> l) {{B}}> r.
Proof. cbn. do 3 st1. apply multistep_0. Qed.
Fixpoint ones (n : nat) : list Sym := match n with O => [] | S n' => 1 :: ones n' end.
Lemma ones_add a b : ones (a + b) = ones a ++ ones b.
Proof. induction a as [|a IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma rep_comm (xs : list Sym) k : concat (repeat xs k) ++ xs = xs ++ concat (repeat xs k).
Proof.
  induction k as [|k IH]; [cbn; rewrite app_nil_r; reflexivity|].
  cbn [repeat concat]. rewrite <- app_assoc, IH. reflexivity.
Qed.
Theorem trips k : forall l r, l {{B}}> ones (3 * k) *> r -[tm]->> (3 * k) / (concat (repeat [0;1;1] k) *> l) {{B}}> r.
Proof.
  induction k as [|k IH]; intros l r; [apply multistep_0|].
  replace (3 * S k) with (3 + 3 * k) by lia. rewrite ones_add.
  change (ones 3) with [1;1;1]. rewrite Str_app_assoc.
  eapply multistep_trans; [apply trip|].
  replace (concat (repeat [0;1;1] (S k)) *> l) with (concat (repeat [0;1;1] k) *> [0;1;1] *> l).
  - apply IH.
  - rewrite <- Str_app_assoc, rep_comm. reflexivity.
Qed.
Definition Vm (m : nat) : list Sym := concat (repeat [0;1;1] (S m)) ++ [1].
Theorem block3 m l r : l {{B}}> [0] *> ones (3 * S m) *> r -[tm]->> (6 + 3 * m) / (Vm m *> l) {{B}}> r.
Proof.
  replace (3 * S m) with (1 + (2 + 3 * m)) by lia. rewrite ones_add. change (ones 1) with [1].
  replace (6 + 3 * m) with (3 + 3 * S m) by lia.
  eapply multistep_trans.
  - change ([0] *> ([1] ++ ones (2 + 3 * m)) *> r) with ([0;1] *> ones (2 + 3 * m) *> r). apply start3.
  - replace ([1] *> ones (2 + 3 * m) *> r) with (ones (3 * S m) *> r)
      by (replace (3 * S m) with (1 + (2 + 3 * m)) by lia; reflexivity).
    unfold Vm. rewrite Str_app_assoc. apply trips.
Qed.
Fixpoint swp3 (fuel : nat) (R : list run) : option (list nat * N * list run) :=
  match fuel with
  | O => None
  | S f =>
    match R with
    | (S1, a) :: (S0, g) :: R' =>
      if (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool then
        let m := N.to_nat (a / 3 - 1) in
        if N.eqb g 1 then
          match R' with
          | (S1, _) :: _ => match swp3 f R' with
                            | Some (ms, g2, R2) => Some (m :: ms, g2, R2)
                            | None => Some ([m], g, R') end
          | _ => Some ([m], g, R')
          end
        else if N.ltb 1 g then Some ([m], g, R') else None
      else None
    | _ => None
    end
  end.
Definition blocks (ms : list nat) : list Sym := concat (map (fun m => [0] ++ ones (3 * S m)) ms).
Definition outs (ms : list nat) : list Sym := concat (rev (map Vm ms)).
Definition cnt (ms : list nat) : nat := fold_right (fun m acc => 6 + 3 * m + acc)%nat 0%nat ms.
Theorem sweep3 ms : forall l r, l {{B}}> blocks ms *> r -[tm]->> cnt ms / (outs ms *> l) {{B}}> r.
Proof.
  induction ms as [|m ms IH]; intros l r; [apply multistep_0|].
  unfold blocks, outs. cbn [map concat rev fold_right cnt]. fold (blocks ms).
  rewrite !Str_app_assoc.
  eapply multistep_trans; [apply block3|].
  rewrite concat_app. cbn [concat]. rewrite app_nil_r, Str_app_assoc. apply IH.
Qed.
Lemma ones_lpow n r : ones n *> r = [1]^^n *> r.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [ones Str_app lpow]. rewrite IH. reflexivity. Qed.
Lemma blocks_cons m ms x : blocks (m :: ms) *> x = blocks [m] *> blocks ms *> x.
Proof. unfold blocks. cbn [map concat]. rewrite app_nil_r, Str_app_assoc. reflexivity. Qed.
Lemma swp3_spec fuel : forall R ms g R', swp3 fuel R = Some (ms, g, R') ->
  (1 <= g)%N /\ ms <> [] /\ forall r, [0] *> den R r = blocks ms *> [0]^^(N.to_nat g) *> den R' r.
Proof.
  induction fuel as [|f IH]; intros R ms g R' H; cbn [swp3] in H; [discriminate|].
  destruct R as [|[[] a] [|[[] g0] R1]]; try discriminate.
  destruct (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool eqn:Ea; [|discriminate].
  apply andb_prop in Ea as [Ea1 Ea2]. apply N.ltb_lt in Ea1. apply N.eqb_eq in Ea2.
  set (m := N.to_nat (a / 3 - 1)) in *.
  assert (Ham : N.to_nat a = 3 * S m).
  { unfold m. pose proof (N.div_mod a 3 ltac:(lia)) as D. rewrite Ea2 in D. lia. }
  assert (Hb : forall X, [0] *> den ((S1, a) :: (S0, g0) :: R1) X = blocks [m] *> [0]^^(N.to_nat g0) *> den R1 X).
  { intro X. unfold blocks. cbn [map concat den]. rewrite app_nil_r, Ham, Str_app_assoc, ones_lpow. reflexivity. }
  destruct (N.eqb_spec g0 1) as [->|Hg1].
  - destruct R1 as [|[[] a1] R2]; cbn beta iota in H.
    + injection H as <- <- <-. split; [lia|]. split; [discriminate|]. exact Hb.
    + injection H as <- <- <-. split; [lia|]. split; [discriminate|]. exact Hb.
    + match type of H with context [swp3 ?x ?y] => destruct (swp3 x y) as [[[ms2 g2] R3]|] eqn:E end;
        cbn beta iota in H.
      * injection H as <- <- <-. destruct (IH _ _ _ _ E) as [Hg [_ HR]].
        split; [exact Hg|]. split; [discriminate|]. intro X.
        rewrite Hb, (blocks_cons m ms2). f_equal. rewrite <- HR. reflexivity.
      * injection H as <- <- <-. split; [lia|]. split; [discriminate|]. exact Hb.
  - destruct (N.ltb_spec 1 g0) as [Hg|]; [|discriminate].
    injection H as <- <- <-. split; [lia|]. split; [discriminate|]. exact Hb.
Qed.
Fixpoint pushVm (m : nat) (LL : list run) : list run :=
  match m with O => (S0, 1%N) :: (S1, 3%N) :: LL | S m' => (S0, 1%N) :: (S1, 2%N) :: pushVm m' LL end.
Fixpoint pushOuts (ms : list nat) (LL : list run) : list run :=
  match ms with [] => LL | m :: ms' => pushOuts ms' (pushVm m LL) end.
Lemma pushVm_den m LL X : den (pushVm m LL) X = Vm m *> den LL X.
Proof.
  unfold Vm. induction m as [|m IH]; [reflexivity|].
  cbn [pushVm den]. rewrite IH. cbn [repeat concat]. rewrite <- !Str_app_assoc. reflexivity.
Qed.
Lemma pushOuts_den ms : forall LL X, den (pushOuts ms LL) X = outs ms *> den LL X.
Proof.
  induction ms as [|m ms IH]; intros LL X; [reflexivity|].
  cbn [pushOuts]. rewrite IH, pushVm_den. unfold outs. cbn [map rev]. rewrite concat_app.
  cbn [concat]. rewrite app_nil_r, Str_app_assoc. reflexivity.
Qed.
Definition try_sweep3 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (B, LL, S0, RR) =>
    match swp3 (length RR) RR with
    | Some (ms, g, R') => Some ((B, pushOuts ms LL, S0, pushn S0 (g - 1) R'), N.of_nat (cnt ms))
    | None => None
    end
  | _ => None
  end.
Theorem try_sweep3_sound c c' k : try_sweep3 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_sweep3]; try discriminate.
  destruct (swp3 (length RR) RR) as [[[ms g] R']|] eqn:E; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (swp3_spec _ _ _ _ _ E) as [Hg [_ HR]].
  pose proof (sweep3 ms (den LL 0inf) ([0]^^(N.to_nat g) *> den R' 0inf)) as Hrun.
  rewrite <- HR in Hrun.
  exists (cnt ms). split; [lia|].
  rewrite !denote_eq, pushOuts_den, pushn_den.
  replace (N.to_nat g) with (S (N.to_nat (g - 1))) in Hrun by lia.
  exact Hrun.
Qed.
End lin3s4_sweep3.

Module lin3s12_sweep.
Import lin3b2_rle lin3s4_sweep3.
Fixpoint swp3S (R : list run) : option (list nat * N * list run) :=
  match R with
  | (S1, a) :: (S0, g) :: R' =>
    if (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool then
      let m := N.to_nat (a / 3 - 1) in
      if N.eqb g 1 then
        match R' with
        | (S1, _) :: _ => match swp3S R' with
                          | Some (ms, g2, R2) => Some (m :: ms, g2, R2)
                          | None => Some ([m], g, R') end
        | _ => Some ([m], g, R')
        end
      else if N.ltb 1 g then Some ([m], g, R') else None
    else None
  | _ => None
  end.
Lemma swp3_S n : forall R, length R <= n -> swp3 n R = swp3S R.
Proof.
  induction n as [|n IH]; intros R HL.
  - destruct R; [reflexivity|cbn in HL; lia].
  - destruct R as [|[[] a] [|[[] g] R']]; try reflexivity.
    cbn [swp3 swp3S]. cbn [length] in HL.
    destruct (N.ltb 0 a && N.eqb (N.modulo a 3) 0)%bool; [|reflexivity].
    destruct (N.eqb g 1); [|reflexivity].
    destruct R' as [|[[] a1] R2]; try reflexivity.
    rewrite IH by (cbn [length] in *; lia). reflexivity.
Qed.
Definition try_sweep3F (c : rcfg) : option (rcfg * N) :=
  match c with
  | (B, LL, S0, RR) =>
    match swp3S RR with
    | Some (ms, g, R') => Some ((B, pushOuts ms LL, S0, pushn S0 (g - 1) R'), N.of_nat (cnt ms))
    | None => None
    end
  | _ => None
  end.
Theorem try_sweep3F_eq c : try_sweep3F c = try_sweep3 c.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; try reflexivity. cbn [try_sweep3F try_sweep3].
  rewrite (swp3_S (length RR) RR (le_n _)). reflexivity.
Qed.
End lin3s12_sweep.

Module lin3s13_fdacc.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s10_lm.
Definition flevelB6 (q : nat) (T : tailT) (s : N) : option N :=
  match roundT (enc (lin3s3_fdesc.phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) T with
  | Some (_, _, c) => Some (lin3s5_vdesc.usedWQ (FO q T) s s + N.of_nat (lin3s6_fdesc.usedEndF6 q T) + N.of_nat c)%N
  | None => None
  end.
Definition flevelB10 (q : nat) (T : tailT) (s : N) : option N :=
  if (tail_eqb T tE || tail_eqb T t1)%bool then
    match lin3s9_fresh.findp 64 1 q with
    | Some p =>
      if (s =? 2 * lin3e0_fastphi.LpF q - 2)%N then Some (lin3s9_fresh.freshB q p)
      else Some (lin3s5_vdesc.usedWQ (FO q T) s s + lin3s9_flev.cF q p)%N
    | None => flevelB6 q T s
    end
  else flevelB6 q T s.
Definition lim (G : N) (o : option N) := match o with Some b => if (b <=? G)%N then Some b else None | None => None end.
Lemma flevelB10_ok q T s G : lim G (flevelB10 q T s) = lin3s3_fdesc.flevel q T s G.
Proof.
  assert (E6 : forall G, lin3s6_fdesc.flevel6 q T s G = lin3s3_fdesc.flevel q T s G).
  { intro. unfold lin3s6_fdesc.flevel6, lin3s3_fdesc.flevel. rewrite lin3s6_fdesc.usedEndF6_eq, lin3s5_vdesc.usedWQ_eq, lin3s4_traing.usedW_eq. reflexivity. }
  rewrite <- E6. unfold flevelB10. assert (B : lim G (flevelB6 q T s) = lin3s6_fdesc.flevel6 q T s G)
    by (unfold flevelB6, lin3s6_fdesc.flevel6; destruct (roundT _ _) as [[[? ?] ?]|]; reflexivity).
  destruct (tail_eqb T tE || tail_eqb T t1)%bool eqn:ET; [|exact B]. destruct (lin3s9_fresh.findp 64 1 q) as [p|] eqn:Hp; [|exact B].
  pose proof (lin3s9_fresh.tail_or T ET) as HT. destruct (N.eqb_spec s (2 * lin3e0_fastphi.LpF q - 2)) as [Es|_].
  - rewrite lin3e0_fastphi.LpF_eq in Es. subst s. symmetry. apply (lin3s9_fresh.freshB_eq q T p G HT Hp).
  - symmetry. apply (lin3s9_flev.flevel6_fast q T s G p HT Hp).
Qed.
Fixpoint fdescA (fuel q : nat) (T : tailT) (s n G0 A : N) (acc : list N) {struct fuel} : nat * N * N * N * list N :=
  match fuel with
  | O => (q, s, n, A, acc)
  | S f =>
    if Nat.leb 2 q then
      match flevelB10 q T s with
      | Some b => if (A + b <=? G0)%N then
                    fdescA f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N G0 (A + b)%N
                           (2%N :: lin3s9_tok.tokT q s n :: acc)
                  else (q, s, n, A, acc)
      | None => (q, s, n, A, acc)
      end
    else (q, s, n, A, acc)
  end.
Theorem fdescA_ok fuel : forall q T s n G0 A acc, (A <= G0)%N ->
  let '(q', s', n', A', acc') := fdescA fuel q T s n G0 A acc in lin3s3_fdesc.fdesc fuel q T s n (G0 - A)%N acc = (q', s', n', (G0 - A')%N, acc').
Proof.
  induction fuel as [|f IH]; intros q T s n G0 A acc HA; cbn [fdescA lin3s3_fdesc.fdesc]; [reflexivity|]. destruct (Nat.leb 2 q); [|reflexivity].
  rewrite <- flevelB10_ok, lin3s9_tok.tokT_eq. destruct (flevelB10 q T s) as [b|]; [|reflexivity]. cbn [lim]. destruct (N.leb_spec (A + b) G0) as [Hb|Hb].
  - replace (b <=? G0 - A)%N with true by (symmetry; apply N.leb_le; lia). replace (G0 - A - b)%N with (G0 - (A + b))%N by lia. apply IH. lia.
  - replace (b <=? G0 - A)%N with false by (symmetry; apply N.leb_gt; lia). reflexivity.
Qed.
Definition fdesc_out12_vA (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * N) :=
  match vdec v with
  | Some (FO q Tq, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q Tq) s)))%bool then
      match fdescA q q (vT v) s (vn v) G 0%N [] with
      | (q', s', n', A', acc') =>
        if Nat.ltb q' q then
          Some (lm_out (lin3s3_ret.stackN acc' ++ vL0 v) n' (enc (lin3e1b_fastphi2.phiONW2 q' s')) (vT v)
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end), 0%N)
        else None
      end
    else None
  | _ => None
  end.
Definition try_fdesc12_vA (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt => fdesc_out12_vA v G (Some Rt)
  | [] => fdesc_out12_vA v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | _ => None
  end
  else None.
Lemma try_fdesc12_vA_ok c v : mklmv c = Some v -> try_fdesc12_vA v c = lin3s3_fdesc.try_fdesc c.
Proof.
  intro H. lmopen H. unfold try_fdesc12_vA, lin3s3_fdesc.try_fdesc. lmred. lmrw. destruct (_ || _)%bool; [|reflexivity].
  assert (K : forall G Rt, fdesc_out12_vA (mkv n L0 Dg T R') G Rt = lin3s3_fdesc.fdesc_out n L0 Dg T G Rt).
  { intros G Rt. unfold fdesc_out12_vA, lin3s3_fdesc.fdesc_out. lmred. destruct (decodeW Dg T) as [[[P T'|q Tq|P|P] s]|]; try reflexivity.
    rewrite phiv_eq, <- lin3e0_fastphi.LpF_eq. cbn [fst lin3e1b_fastphi2.phiFNW2]. unfold lin3s3_fdesc.phiOF. destruct (_ && _)%bool; [|reflexivity].
    pose proof (fdescA_ok q q T s n G 0%N [] ltac:(lia)) as E. destruct (fdescA q q T s n G 0%N []) as [[[[q' s'] n'] A'] acc'].
    rewrite N.sub_0_r in E. rewrite E. reflexivity. }
  destruct R' as [|[[] G] Rt]; rewrite ?K; reflexivity.
Qed.
Definition try_fdesc13_vA (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match try_fdescB_v v c with Some r => Some r | None => try_fdesc12_vA v c end.
Lemma try_fdesc13_vA_ok c v : mklmv c = Some v -> try_fdesc13_vA v c = lin3s9_flev.try_fdesc13 c.
Proof. intro H. unfold try_fdesc13_vA, lin3s9_flev.try_fdesc13. rewrite (try_fdescB_v_eq c v H), (try_fdesc12_vA_ok c v H). reflexivity. Qed.
End lin3s13_fdacc.

Module lin3s4_ident.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7.
Fixpoint wtakeC (n : nat) (R : list run) (acc : list Sym) : option (list Sym * N * list run) :=
  match n with
  | O => None
  | S n' =>
    match R with
    | (S0, h) :: R' => if (8 <? h)%N then Some (acc, h, R')
                       else if (h =? 0)%N then None else wtakeC n' R' (acc ++ repeat S0 (N.to_nat h))
    | (S1, h) :: R' => if (64 <? h)%N then None else if (h =? 0)%N then None else wtakeC n' R' (acc ++ repeat S1 (N.to_nat h))
    | [] => None
    end
  end.
Lemma wtakeC_spec n : forall R acc w h R', wtakeC n R acc = Some (w, h, R') ->
  acc *> den R 0inf = w *> [S0]^^(N.to_nat h) *> den R' 0inf.
Proof.
  induction n as [|n IH]; intros R acc w h R' Hw; [discriminate|].
  destruct R as [|[b h0] R]; cbn [wtakeC] in Hw; [discriminate|].
  destruct b.
  - destruct (8 <? h0)%N.
    + injection Hw as <- <- <-. reflexivity.
    + destruct (h0 =? 0)%N; [discriminate|]. rewrite <- (IH _ _ _ _ _ Hw). cbn [den].
      rewrite Str_app_assoc, lin3m3_chain.repeat_lpow. reflexivity.
  - destruct (64 <? h0)%N; [discriminate|]. destruct (h0 =? 0)%N; [discriminate|].
    rewrite <- (IH _ _ _ _ _ Hw). cbn [den]. rewrite Str_app_assoc, lin3m3_chain.repeat_lpow. reflexivity.
Qed.
Definition try_ident (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some Rt =>
          match wtakeC 64 Rt [] with
          | Some ([], _, _) => None
          | Some (w, h, R') =>
            let cells := tc T ++ w in
            match lin3m3_chain.tokz cells 0 [] with
            | Some (Y, T') =>
              if sym_list_eqb (flat Y ++ tc T') cells then
                match lin3s4_iter.itl lin3s4_iter.maxIter (enc Dg ++ Y) T' h 0 0 with
                | (Z, T'', k, u) =>
                  if Nat.leb 1 k then
                    Some (lm_out L0 (n + 3 * N.of_nat k) Z T'' (pushn S0 (h - N.of_nat u) R'), N.of_nat k)
                  else None
                end
              else None
            | None => None
            end
          | None => None
          end
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Theorem try_ident_sound c c' k : try_ident c = Some (c', k) -> LB (denote c) (denote c') k.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; cbn [try_ident]; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E1; [|discriminate].
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [Rt|] eqn:E2; [|discriminate].
  destruct (wtakeC 64 Rt []) as [[[w h] R']|] eqn:Ew; [|discriminate].
  destruct w as [|w0 w1]; [discriminate|]. set (w := w0 :: w1) in *.
  destruct (lin3m3_chain.tokz (tc T ++ w) 0 []) as [[Y T']|]; [|discriminate].
  destruct (sym_list_eqb (flat Y ++ tc T') (tc T ++ w)) eqn:Ec; [|discriminate].
  apply sym_list_eqb_eq in Ec.
  destruct (lin3s4_iter.itl lin3s4_iter.maxIter (enc Dg ++ Y) T' h 0 0) as [[[Z T''] k0] u] eqn:EI.
  destruct (Nat.leb_spec 1 k0) as [Hk|]; [|discriminate].
  intro H. apply Some_pair_inj in H. destruct H as [<- <-].
  destruct (lin3s4_iter.itl_spec _ _ _ _ _ _ _ _ _ _ EI) as [Hu (j & uj & Ek & Eu & HI)].
  cbn [plus] in Ek, Eu. subst j uj.
  pose proof (lm_in LL RR n L0 (enc Dg) T _ E1 E2) as HE.
  assert (Hx : forall a b c2 k2, a = b -> LB b c2 k2 -> LB a c2 k2) by (intros a0 b0 c2 k2 ->; exact (fun h => h)).
  apply (Hx _ _ _ _ HE).
  pose proof (wtakeC_spec 64 Rt [] w h R' Ew) as EW. cbn [Str_app] in EW. rewrite EW.
  rewrite (lin3m3_chain.ident_cfg _ _ _ Y T T' w _ Ec).
  rewrite lm_out_den, pushn_den.
  destruct (iterC_steps k0 (enc Dg ++ Y) T' Z T'' u (den L0 0inf) (N.to_nat n) (N.to_nat h - u) (den R' 0inf) HI)
    as (t & Ht & Hrun).
  replace (u + (N.to_nat h - u)) with (N.to_nat h) in Hrun by lia.
  exists t. split; [lia|].
  replace (N.to_nat (n + 3 * N.of_nat k0)) with (3 * k0 + N.to_nat n) by lia.
  replace (N.to_nat (h - N.of_nat u)) with (N.to_nat h - u) by lia.
  exact Hrun.
Qed.
End lin3s4_ident.

Module lin3e55_reent.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d25_window lin3d27_death lin3d28_climb lin3d32_rho
 lin3d32_climb lin3d42_bend lin3d44_partial lin3m2_reent lin3s2_train lin3m3_reent lin3m3_beven.
Theorem reent_run P G H0 H1 e st l0 r : (1 <= P)%nat -> reentChk P G H0 H1 = Some (e, st) ->
  e = (Z.of_N G - Uout P)%Z /\
  st = stepm (S P) (cstep P e (N.to_nat H0)) (N.to_nat H1) /\
  (0 <= Uout (S P) + st)%Z /\
  cfgR l0 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^(N.to_nat G) *> trainR [N.to_nat H0; N.to_nat H1] r) -[tm]->+
  cfgR (ls l0 [2; 3 + mRe P e (N.to_nat H0)]) 2 (enc (phiO (S P) (fresh (S P))))
       (tc t1 *> [S0]^^(Z.to_nat (Uout (S P) + st)) *> r).
Proof.
  intros HP EC. unfold reentChk in EC.
  destruct (climbChk P ((Z.of_N G - UoN P) + lin3m2_rcfg.c1F P) [Z.of_N H0] (0%nat, [])) as [[[Pt ft] ot]|] eqn:EK;
    [|discriminate].
  destruct (Z.leb _ _ && _ && _)%bool eqn:Eb; [|discriminate].
  injection EC as <- <-.
  apply andb_prop in Eb as [Eb Hh]. apply andb_prop in Eb as [Hc Hev].
  apply Z.leb_le in Hc. apply Z.leb_le in Hh.
  rewrite lin3m2_rcfg.c1F_eq in EK by exact HP.
  rewrite !UoN_eq in *. rewrite TN_eq in Hc. rewrite <- (lin3d39_inst.cAN_eq (S P) ltac:(lia)), pw2_eq in Hh |- *.
  set (e := (Z.of_N G - Uout P)%Z) in *.
  assert (EK' : climbChk P (e + c1 P) (map Z.of_nat [N.to_nat H0]) (0%nat, []) = Some (Pt, ft, ot))
    by (cbn [map]; rewrite N_nat_Z; exact EK).
  destruct (climbChk_sound [N.to_nat H0] P e (0%nat, []) Pt ft ot HP EK') as (HC & _ & _).
  rewrite cstepN_eq in Hc, Hev, Hh |- * by exact HP.
  set (e1 := cstep P e (N.to_nat H0)) in *.
  assert (Est : stepZ (Uout (S P)) (cA (S P)) (2 ^ muZ (S P)) e1 H1 = stepm (S P) e1 (N.to_nat H1)).
  { rewrite stepm_eq. unfold stepZ. rewrite N_nat_Z. lia. }
  rewrite Est in Hh |- *.
  assert (HT : TrainOK (S P) e1 [N.to_nat H1]) by (cbn [TrainOK]; repeat split; try assumption; lia).
  pose proof (reent_step_x P e (N.to_nat H0) (N.to_nat H1) l0 r HP ltac:(unfold e; lia) HC HT) as R.
  fold e1 in R.
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
  replace (N.to_nat G) with (Z.to_nat (Uout P + e)) by (unfold e; lia).
  exact R.
Qed.
Theorem beven_run P G H' e' st l0 n R : bevenChk P G H' = Some (e', st) ->
  exists p, P = S (S p) /\ (1 <= p)%nat /\ e' = (Z.of_N G - Uout P - Kturn (S p))%Z /\
    st = stepm (S p) e' (N.to_nat H') /\ (Kd (S p) <= st)%Z /\
    cfgR l0 n (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H') *> R) -[tm]->+
    l0 {{C}}> [S1;S0] *> rs (repeat Tp (S (mshedB P n)))
      ([S0] *> trainR (map S (mmem (S p) e' :: Mdeath (S p) 2))
         (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^(Z.to_nat (st - Kd (S p))) *> R))).
Proof.
  intro EB. unfold bevenChk in EB.
  destruct (Nat.leb 3 P && _ && _ && _ && _ && _)%bool eqn:Eb; [|discriminate].
  injection EB as <- <-.
  repeat (apply andb_prop in Eb as [Eb ?]).
  match goal with
  | H1 : Nat.leb 3 P = true, H2 : Z.leb 0 _ = true, H3 : Z.leb _ (- _) = true, H4 : Z.even _ = true,
    H5 : Z.leb 0 (_ + _) = true, H6 : Z.leb (lin3m2_rcfg.KdF _) _ = true |- _ =>
      apply Nat.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3; apply Z.leb_le in H5;
      apply Z.leb_le in H6; rename H1 into H3P, H2 into Hroom, H3 into Hc, H4 into Hev, H5 into Hh, H6 into HKd
  end.
  destruct (ex_intro (fun p => P = S (S p)) (P - 2)%nat ltac:(lia)) as [p EP]. subst P.
  replace (S (S p) - 1)%nat with (S p) in * by lia.
  rewrite lin3m2_rcfg.KturnF_eq, !UoN_eq, TN_eq, lin3m2_rcfg.KdF_eq, <- (lin3d39_inst.cAN_eq (S p) ltac:(lia)),
    pw2_eq in *.
  set (e := (Z.of_N G - Uout (S (S p)) - Kturn (S p))%Z) in *.
  assert (Est : stepZ (Uout (S p)) (cA (S p)) (2 ^ muZ (S p)) e H' = stepm (S p) e (N.to_nat H')).
  { rewrite stepm_eq. unfold stepZ. rewrite N_nat_Z. lia. }
  rewrite Est in *.
  pose proof (beven_end p l0 n (N.to_nat G) (N.to_nat H') R ltac:(lia) ltac:(unfold e in Hroom; lia)) as R1.
  rewrite N_nat_Z in R1. fold e in R1.
  specialize (R1 ltac:(cbn [TrainOK]; repeat split; try assumption; lia) HKd).
  exists p. split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact HKd|].
  exact R1.
Qed.
End lin3e55_reent.

Module lin3e25_sim.
Import lin3r_rules lin3d25_train lin3b2_rle.
Fixpoint trN (gs : list N) (Y : list run) : list run :=
  match gs with [] => Y | g :: gs' => (S1, 6%N) :: (S0, g) :: trN gs' Y end.
Lemma trN_den gs : forall Y r, den (trN gs Y) r = trainR (map N.to_nat gs) (den Y r).
Proof. induction gs as [|g gs IH]; intros Y r; [reflexivity|]. cbn [trN den map trainR]. rewrite IH. reflexivity. Qed.
Definition hcN (q : nat) : list N := map Z.to_N (lin3d32_climb.hcZ q).
Lemma hcN_eq q : map N.to_nat (hcN q) = lin3d32_climb.hc q.
Proof.
  unfold hcN. rewrite <- lin3d32_climb.hcZ_eq, !map_map.
  rewrite <- (map_id (lin3d32_climb.hc q)) at 2. apply map_ext. intro a. lia.
Qed.
Definition DdR : list run := [(S1, 12%N); (S0, 1%N); (S1, 2%N)].
Lemma DdR_den Y r : den (DdR ++ Y) r = lin3d28_dd.Dd *> den Y r.
Proof. reflexivity. Qed.
End lin3e25_sim.

Module lin3e57_fun.
Import lin3r_round lin3d25_comp lin3d25_train lin3d26_debris lin3d28_dd lin3b2_rle lin3e25_sim.
Module KO := lin3s13_konst.
Local Open Scope Z_scope.
Lemma Uo_eq P : lin3s9_uo.UoQ P = Uout P.
Proof. rewrite lin3s9_uo.UoQ_eq. apply lin3d25_window.UoN_eq. Qed.
Lemma Kt_eq P : KO.KturnF13 P = Kturn P.
Proof. rewrite KO.KturnF13_eq. apply lin3m2_rcfg.KturnF_eq. Qed.
Local Close Scope Z_scope.
Local Open Scope N_scope.
Fixpoint lN_eqb (a b : list N) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (N.eqb x y && lN_eqb a' b')%bool
  | _, _ => false
  end.
Lemma lN_eqb_true a : forall b, lN_eqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply N.eqb_eq in H1. rewrite H1, (IH _ H2). reflexivity.
Qed.
Lemma far_den p Fb X :
  den (trN (hcN p) (DdR ++ (S0, Fb) :: X)) 0inf = trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> den X 0inf).
Proof. rewrite trN_den, hcN_eq, DdR_den. reflexivity. Qed.
Lemma ls_two l (a b : nat) K T : ls l ((a :: b :: K) ++ T) = ls (ls l (K ++ T)) [a; b].
Proof. exact (ls_app' l [a; b] (K ++ T)). Qed.
Local Open Scope Z_scope.
End lin3e57_fun.

Module lin3d27_orbit.
Import lin3t_round lin3k_phi lin3d16_seeds lin3d18_frame lin3d20_eA lin3d25_comp lin3d25_train lin3d26_debris.
Local Open Scope nat_scope.
Lemma HyB_const n : 1 <= n -> (0 <= z1k n - Kturn (pk n - 1) + Uout (pk n - 1))%Z.
Proof.
  intro Hn. pose proof (pk_ge n) as Hpk. set (p := pk n - 1).
  assert (Hp : 1 <= p) by (unfold p; lia).
  pose proof (Ul_top p Hp) as U.
  destruct (UO_step p t1 (2 * Lp p - 1) (or_intror eq_refl) ltac:(pose proof (Lp_pos p); lia)) as (c & E & Hc & _).
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in E by lia.
  assert (Hz : (4 <= z1k n)%Z).
  { destruct n as [|n']; [clear - Hn; lia|]. destruct (level_closed n') as (_ & _ & _ & _ & _ & _ & H1 & _).
    rewrite H1. pose proof (Lp_pos n'). lia. }
  unfold Kturn, Uout. destruct Hc as [-> | ->]; lia.
Qed.
End lin3d27_orbit.

Module lin3e65_tail.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_seeds lin3d18_frame lin3d20_eA lin3d25_comp lin3d25_train lin3d26_debris
 lin3d44_partial lin3m1_shed lin3d26_hand lin3d27_levels lin3d27_orbit lin3e57_fun.
Module KO := lin3s13_konst.
Local Open Scope Z_scope.
Definition tokB3 (s n : N) : nat := 6 + (3 * N.to_nat s + N.to_nat n).
Definition tokB1 (m : nat) : nat := 3 + mS (2 * Lp (pk (S m)) - 2 - wk m) 2.
Definition gapB (m : nat) : Z := Uout (pk (S m) - 1) + z1k (S m) - Kturn (pk (S m) - 1).
Theorem tailB_run m s nn a H l0 r : LateComp (S m) -> (N.to_nat s <= 2 * Lp (pk (S m)))%nat ->
  Z.of_N a = UO (pk (S m)) t1 (N.to_nat s) + (10 - 58 * Z.of_nat (Lp m)) ->
  Z.of_N H = 2 ^ muZ (pk (S m)) + 1200 * Z.of_nat (Lp m) + 676 ->
  cfgR l0 (N.to_nat nn) (enc (phiO (pk (S m)) (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat a) *> mk6 *> [S0]^^(N.to_nat H) *> r) -[tm]->+
  cfgR (ls (ls l0 [2%nat; tokB3 s nn]) [2%nat; tokB1 m]) 2 (enc (phiO (pk (S m) - 1) (fresh (pk (S m) - 1))))
       (tc t1 *> [S0]^^(Z.to_nat (gapB m)) *> r).
Proof.
  intros HLC Hs Ha HH. set (n := S m) in *. set (P := pk n) in *.
  destruct (level_closed m) as (_ & _ & _ & _ & HB & H0 & _). cbv zeta in HB, H0. fold n in HB, H0.
  pose proof (cA_closed m) as HcA. fold n in HcA. fold P in HcA.
  pose proof (pk_ge n) as Hpk. fold P in Hpk.
  destruct (late_entry_level n ltac:(unfold n; lia) HLC (N.to_nat s) l0 (N.to_nat nn) (N.to_nat H) r Hs
              ltac:(fold P; rewrite HB; lia) ltac:(fold P; rewrite H0, HcA; lia)) as (G & h & HG & Hh & R1).
  fold P in HG, Hh, R1. rewrite HB in HG.
  assert (EG : G = N.to_nat a) by lia. subst G.
  replace (n - 1)%nat with m in Hh, R1 by (unfold n; lia).
  rewrite lin3d26_debris.shed_base_ls in R1.
  pose proof (HyB_const n ltac:(unfold n; lia)) as Hy. fold P in Hy.
  assert (ESP : S (P - 1) = P) by lia.
  pose proof (wk_room n ltac:(unfold n; lia)) as Hwr. fold P in Hwr.
  replace (n - 1)%nat with m in Hwr by (unfold n; lia).
  pose proof (shed_x (P - 1) (2 * Lp P - 2 - wk m) (z1k n) h (Z.to_nat (gapB m))
                (ls l0 [2%nat; (3 + (3 + (3 * N.to_nat s + N.to_nat nn)))%nat]) 2 r ltac:(lia)
                ltac:(rewrite ESP; lia) ltac:(rewrite ESP; lia) ltac:(unfold gapB; fold n; fold P; lia)) as R2.
  rewrite ESP in R2.
  eapply progress_trans; [exact R1|].
  exact R2.
Qed.
Lemma gapB_val m : (lin3s9_uo.UoQ (pk (S m) - 1) - KO.KturnF13 (pk (S m) - 1) =? -4) = true ->
  gapB m = 834 + 1382 * Z.of_nat (Lp m).
Proof.
  intro H. apply Z.eqb_eq in H. rewrite Uo_eq, Kt_eq in H.
  destruct (level_closed m) as (_ & _ & _ & _ & _ & _ & H1 & _). cbv zeta in H1.
  unfold gapB. rewrite H1. lia.
Qed.
End lin3e65_tail.

Module lin3s14_fdesc.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_lm lin3s13_fdacc lin3s3_ret lin3s11_tape lin3s14_ltape.
Fixpoint fdescS (fuel q : nat) (T : tailT) (s n G0 A : N) {struct fuel} : nat * N * N * N :=
  match fuel with
  | O => (q, s, n, A)
  | S f =>
    if Nat.leb 2 q then
      match flevelB10 q T s with
      | Some b => if (A + b <=? G0)%N then
                    fdescS f (q - 1) T (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N 2%N G0 (A + b)%N
                  else (q, s, n, A)
      | None => (q, s, n, A)
      end
    else (q, s, n, A)
  end.
Lemma tokT_fresh q : lin3s9_tok.tokT q (2 * lin3e0_fastphi.LpF q - 2) 2 = tok q.
Proof. unfold lin3s9_tok.tokT. rewrite N.eqb_refl, N.eqb_refl. reflexivity. Qed.
Theorem fdescS_fresh fuel : forall q T G0 A acc q' s' n' A',
  fdescS fuel q T (2 * lin3e0_fastphi.LpF q - 2) 2 G0 A = (q', s', n', A') ->
  fdescA fuel q T (2 * lin3e0_fastphi.LpF q - 2) 2 G0 A acc = (q', s', n', A', toksN (S q') (q - q') ++ acc) /\ (q' <= q)%nat.
Proof.
  induction fuel as [|f IH]; intros q T G0 A acc q' s' n' A' H; cbn [fdescS fdescA] in *.
  - injection H as <- <- <- <-. rewrite Nat.sub_diag. split; reflexivity.
  - destruct (Nat.leb_spec 2 q) as [Hq|Hq].
    + destruct (flevelB10 q T _) as [b|].
      * destruct (A + b <=? G0)%N.
        -- destruct (IH _ _ _ _ (2%N :: lin3s9_tok.tokT q (2 * lin3e0_fastphi.LpF q - 2) 2 :: acc) _ _ _ _ H) as [E Hle].
           rewrite E. split; [|lia]. rewrite tokT_fresh. f_equal.
           replace (q - q')%nat with ((q - 1 - q') + 1)%nat by lia. rewrite toksN_add, <- app_assoc.
           replace (S q' + (q - 1 - q'))%nat with q by lia. reflexivity.
        -- injection H as <- <- <- <-. rewrite Nat.sub_diag. split; reflexivity.
      * injection H as <- <- <- <-. rewrite Nat.sub_diag. split; reflexivity.
    + injection H as <- <- <- <-. rewrite Nat.sub_diag. split; reflexivity.
Qed.
Theorem fdescS_gen f q T s n G0 A acc q' s' n' A' :
  fdescS (S f) q T s n G0 A = (q', s', n', A') -> (q' < q)%nat ->
  fdescA (S f) q T s n G0 A acc = (q', s', n', A', toksN (S q') (q - 1 - q') ++ 2%N :: lin3s9_tok.tokT q s n :: acc).
Proof.
  intros H Hlt. cbn [fdescS fdescA] in *.
  destruct (Nat.leb_spec 2 q) as [Hq|Hq]; [|injection H as <- _ _ _; lia].
  destruct (flevelB10 q T s) as [b|]; [|injection H as <- _ _ _; lia].
  destruct (A + b <=? G0)%N; [|injection H as <- _ _ _; lia].
  destruct (fdescS_fresh f (q - 1) T G0 (A + b) (2%N :: lin3s9_tok.tokT q s n :: acc) _ _ _ _ H) as [E _].
  exact E.
Qed.
Definition fdesc_outS (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * list litem) :=
  match vdec v with
  | Some (FO q Tq, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q Tq) s)))%bool then
      match fdescS q q (vT v) s (vn v) G 0%N with
      | (q', s', n', A') =>
        if Nat.leb (q' + 3) q then
          Some (lm_out (stackN (toksN (S q') 1)) n' (enc (lin3e1b_fastphi2.phiONW2 q' s')) (vT v)
                  (match Rt with Some Rr => pushn S0 (G - A')%N Rr | None => [] end),
                [LTok (S (S q')) (q - 2 - q'); LRuns (stackN [2%N; lin3s9_tok.tokT q s (vn v)] ++ vL0 v)])
        else None
      end
    else None
  | _ => None
  end.
Lemma lm_out_appL L0 n X T R2 Y : appL (lm_out L0 n X T R2) Y = lm_out (L0 ++ Y) n X T R2.
Proof. reflexivity. Qed.
Theorem fdesc_outS_spec v G Rt c1 ZL : fdesc_outS v G Rt = Some (c1, ZL) ->
  fdesc_out12_vA v G Rt = Some (appL c1 (matL ZL), 0%N).
Proof.
  unfold fdesc_outS, fdesc_out12_vA. destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try discriminate.
  destruct (_ && _)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [Eb _]. apply andb_prop in Eb as [Eq _]. apply Nat.leb_le in Eq.
  destruct (fdescS q q (vT v) s (vn v) G 0%N) as [[[q' s'] n'] A'] eqn:E.
  destruct (Nat.leb_spec (q' + 3) q) as [Hl|]; [|discriminate].
  intro H. injection H as <- <-.
  destruct q as [|f]; [lia|].
  rewrite (fdescS_gen f (S f) (vT v) s (vn v) G 0%N [] q' s' n' A' E ltac:(lia)).
  replace (Nat.ltb q' (S f)) with true by (symmetry; apply Nat.ltb_lt; lia).
  rewrite lm_out_appL. f_equal. f_equal. f_equal.
  cbn [matL]. rewrite app_nil_r, !stackN_app.
  replace (S f - 1 - q')%nat with (1 + (S f - 2 - q'))%nat by lia.
  rewrite toksN_add, stackN_app, <- !app_assoc. replace (S q' + 1)%nat with (S (S q')) by lia. reflexivity.
Qed.
Definition try_fdescS (v : lmv) (c : rcfg) : option (rcfg * list litem) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt => fdesc_outS v G (Some Rt)
  | [] => fdesc_outS v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | _ => None
  end
  else None.
Theorem try_fdescS_spec v c c1 ZL : try_fdescS v c = Some (c1, ZL) -> try_fdesc12_vA v c = Some (appL c1 (matL ZL), 0%N).
Proof.
  unfold try_fdescS, try_fdesc12_vA. destruct (_ || _)%bool; [|discriminate].
  destruct (vR v) as [|[[] G] Rt]; try discriminate; apply fdesc_outS_spec.
Qed.
Theorem try_fdescS_sound c v c1 ZL : mklmv c = Some v -> try_fdescS v c = Some (c1, ZL) ->
  LB (denote c) (sdenL ((c1, []), ZL)) 0.
Proof.
  intros Hv H. apply try_fdescS_spec in H.
  rewrite (try_fdesc12_vA_ok c v Hv) in H.
  cbn [sdenL]. rewrite sden_nil. exact (lin3s3_fdesc.try_fdesc_sound _ _ _ H).
Qed.
End lin3s14_fdesc.

Module lin3s14_ffast.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3s13_fdacc lin3s14_ltape lin3s14_fdesc.
Definition fbA (q p : nat) : N :=
  N.of_nat (q - p) + cellsW (blkN p (LpN p - (1 + N.of_nat (q - p)))).
Definition fbB (q p : nat) : N :=
  N.of_nat (q - p) + cellsW (blkN p (LpN p - (3 + N.of_nat (q - p)))).
Definition fbC (q p : nat) : N :=
  if snd (rnd (blkN p (LpN p - (2 + (N.of_nat (q - p) - 1))))) then 4 else 0.
Lemma freshB_eq q p : lin3s9_fresh.freshB q p = (N.shiftl 1 (N.of_nat (2 * q + 3)) - 6 + fbA q p - fbB q p + fbC q p)%N.
Proof. reflexivity. Qed.
Definition dB (q p : nat) : Z := (Z.of_N (fbA q p) - Z.of_N (fbB q p) + Z.of_N (fbC q p) - 6)%Z.
Lemma freshB_split q p : (N.log2 (fbB q p + 6) < N.of_nat (2 * q + 3))%N ->
  Z.of_N (lin3s9_fresh.freshB q p) = (2 ^ Z.of_nat (2 * q + 3) + dB q p)%Z /\ (0 < 2 ^ Z.of_nat (2 * q + 3) + dB q p)%Z.
Proof.
  intro H. apply N.log2_lt_pow2 in H; [|lia].
  rewrite freshB_eq, N.shiftl_1_l. unfold dB.
  lia.
Qed.
Definition lvlD (q : nat) : option Z :=
  match lin3s9_fresh.findp 64 1 q with
  | Some p => if N.ltb (N.log2 (fbB q p + 6)) (N.of_nat (2 * q + 3)) then Some (dB q p) else None
  | None => None
  end.
Fixpoint freshD (fuel q : nat) : option Z :=
  if Nat.ltb q 2 then Some 0%Z else
  match fuel with
  | O => None
  | S f => match lvlD q, freshD f (q - 1) with Some d, Some Dz => Some (d + Dz)%Z | _, _ => None end
  end.
Fixpoint geoT (q : nat) : N :=
  match q with
  | O | S O => 0%N
  | S q' => (N.shiftl 1 (N.of_nat (2 * q + 3)) + geoT q')%N
  end.
Definition geoN (q : nat) : N := if Nat.ltb q 2 then 0%N else ((N.shiftl 1 (N.of_nat (2 * q + 5)) - 128) / 3)%N.
Lemma geoT_3 q : (2 <= q)%nat -> (3 * geoT q + 128 = N.shiftl 1 (N.of_nat (2 * q + 5)))%N.
Proof.
  induction q as [|q IH]; intro Hq; [lia|]. destruct q as [|q]; [lia|].
  destruct q as [|q].
  - reflexivity.
  - change (geoT (S (S (S q)))) with (N.shiftl 1 (N.of_nat (2 * S (S (S q)) + 3)) + geoT (S (S q)))%N.
    rewrite N.mul_add_distr_l. specialize (IH ltac:(lia)). rewrite <- N.add_assoc, IH, !N.shiftl_1_l.
    replace (N.of_nat (2 * S (S (S q)) + 5)) with (2 + N.of_nat (2 * S (S (S q)) + 3))%N by lia.
    replace (N.of_nat (2 * S (S q) + 5)) with (N.of_nat (2 * S (S (S q)) + 3)) by lia.
    rewrite N.pow_add_r. lia.
Qed.
Theorem geoN_eq q : geoN q = geoT q.
Proof.
  unfold geoN. destruct (Nat.ltb_spec q 2) as [Hq|Hq].
  - destruct q as [|[|q]]; [reflexivity|reflexivity|lia].
  - rewrite <- (geoT_3 q Hq). replace (3 * geoT q + 128 - 128)%N with (geoT q * 3)%N by lia.
    apply N.div_mul. lia.
Qed.
Lemma geoT_S q : (2 <= q)%nat -> geoT q = (N.shiftl 1 (N.of_nat (2 * q + 3)) + geoT (q - 1))%N.
Proof. intro Hq. destruct q as [|[|q]]; [lia|lia|]. cbn [geoT]. replace (S (S q) - 1)%nat with (S q) by lia. reflexivity. Qed.
Definition tailOK (T : tailT) : bool := (tail_eqb T tE || tail_eqb T t1)%bool.
Definition fresh (q : nat) : N := (2 * lin3e0_fastphi.LpF q - 2)%N.
Lemma flevelB10_fresh q T p : tailOK T = true -> lin3s9_fresh.findp 64 1 q = Some p ->
  flevelB10 q T (fresh q) = Some (lin3s9_fresh.freshB q p).
Proof.
  intros HT Hp. unfold flevelB10, tailOK in *. rewrite HT, Hp. unfold fresh. rewrite N.eqb_refl. reflexivity.
Qed.
Lemma geoT_small q : (q < 2)%nat -> geoT q = 0%N.
Proof. intro H. destruct q as [|[|q]]; [reflexivity|reflexivity|lia]. Qed.
Lemma lvlD_spec q d : lvlD q = Some d -> exists p, lin3s9_fresh.findp 64 1 q = Some p /\ d = dB q p /\
  Z.of_N (lin3s9_fresh.freshB q p) = (2 ^ Z.of_nat (2 * q + 3) + d)%Z /\ (0 < 2 ^ Z.of_nat (2 * q + 3) + d)%Z.
Proof.
  unfold lvlD. destruct (lin3s9_fresh.findp 64 1 q) as [p|] eqn:Ep; [|discriminate].
  destruct (N.ltb_spec (N.log2 (fbB q p + 6)) (N.of_nat (2 * q + 3))) as [Hl|]; [|discriminate].
  intro H. injection H as <-. exists p. destruct (freshB_split q p Hl) as [E1 E2]. auto.
Qed.
Lemma geoT_Sz q : (2 <= q)%nat -> Z.of_N (geoT q) = (2 ^ Z.of_nat (2 * q + 3) + Z.of_N (geoT (q - 1)))%Z.
Proof. intro Hq. rewrite (geoT_S q Hq), N2Z.inj_add, N.shiftl_1_l, N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Theorem freshD_pos f : forall q Dz, freshD f q = Some Dz -> (0 <= Z.of_N (geoT q) + Dz)%Z.
Proof.
  induction f as [|f IH]; intros q Dz H; cbn [freshD] in H;
    (destruct (Nat.ltb_spec q 2) as [Hq|Hq]; [injection H as <-; rewrite geoT_small by exact Hq; lia|]); [discriminate|].
  destruct (lvlD q) as [d|] eqn:E1; [|discriminate]. destruct (freshD f (q - 1)) as [Dz'|] eqn:E2; [|discriminate].
  injection H as <-. destruct (lvlD_spec _ _ E1) as (p & _ & _ & _ & Hp). specialize (IH _ _ E2).
  rewrite (geoT_Sz q Hq). lia.
Qed.
Lemma freshD_small f q : (q < 2)%nat -> freshD f q = Some 0%Z.
Proof. intro H. destruct f; cbn [freshD]; replace (Nat.ltb q 2) with true by (symmetry; apply Nat.ltb_lt; exact H); reflexivity. Qed.
Theorem fresh_run f : forall q T G0 A Dz, tailOK T = true -> (2 <= q)%nat -> (q - 1 <= f)%nat ->
  freshD f q = Some Dz -> (A + Z.to_N (Z.of_N (geoT q) + Dz) <= G0)%N ->
  fdescS f q T (fresh q) 2 G0 A = (1%nat, fresh 1, 2%N, (A + Z.to_N (Z.of_N (geoT q) + Dz))%N).
Proof.
  induction f as [|f IH]; intros q T G0 A Dz HT Hq Hf HD HG; [lia|].
  cbn [freshD] in HD. replace (Nat.ltb q 2) with false in HD by (symmetry; apply Nat.ltb_ge; lia).
  destruct (lvlD q) as [d|] eqn:E1; [|discriminate]. destruct (freshD f (q - 1)) as [Dz'|] eqn:E2; [|discriminate].
  injection HD as <-. destruct (lvlD_spec _ _ E1) as (p & Ep & _ & Eb & Hb).
  pose proof (freshD_pos _ _ _ E2) as HR.
  set (b := lin3s9_fresh.freshB q p) in *.
  assert (ET : Z.to_N (Z.of_N (geoT q) + (d + Dz')) = (b + Z.to_N (Z.of_N (geoT (q - 1)) + Dz'))%N).
  { rewrite (geoT_Sz q Hq). lia. }
  rewrite ET in HG |- *.
  cbn [fdescS]. replace (Nat.leb 2 q) with true by (symmetry; apply Nat.leb_le; lia).
  rewrite (flevelB10_fresh q T p HT Ep). fold b.
  replace (A + b <=? G0)%N with true by (symmetry; apply N.leb_le; lia).
  change (2 * lin3e0_fastphi.LpF (q - 1) - 2)%N with (fresh (q - 1)).
  destruct (Nat.ltb_spec (q - 1) 2) as [Hq1|Hq1].
  - replace Dz' with 0%Z in * by (rewrite (freshD_small f (q - 1) Hq1) in E2; congruence).
    rewrite (geoT_small (q - 1)) by exact Hq1. change (Z.to_N (Z.of_N 0 + 0)) with 0%N. rewrite N.add_0_r.
    replace (q - 1)%nat with 1%nat by lia.
    destruct f as [|f]; reflexivity.
  - rewrite (IH (q - 1) T G0 (A + b)%N Dz' HT Hq1 ltac:(lia) E2 ltac:(lia)). rewrite N.add_assoc. reflexivity.
Qed.
Definition fastRest (f q : nat) (T : tailT) (G0 A : N) : option (nat * N * N * N) :=
  if (Nat.leb 2 q && Nat.leb (q - 1) f && tailOK T)%bool then
    match freshD f q with
    | Some Dz =>
      let tot := (A + Z.to_N (Z.of_N (geoN q) + Dz))%N in
      if (tot <=? G0)%N then Some (1%nat, fresh 1, 2%N, tot) else None
    | None => None
    end
  else None.
Theorem fastRest_spec f q T G0 A r : fastRest f q T G0 A = Some r -> fdescS f q T (fresh q) 2 G0 A = r.
Proof.
  unfold fastRest. destruct (Nat.leb_spec 2 q); [|discriminate]. destruct (Nat.leb_spec (q - 1) f); [|discriminate].
  destruct (tailOK T) eqn:HT; [|discriminate]. cbn [andb].
  destruct (freshD f q) as [Dz|] eqn:ED; [|discriminate]. rewrite geoN_eq.
  destruct (N.leb_spec (A + Z.to_N (Z.of_N (geoT q) + Dz)) G0) as [HG|]; [|discriminate].
  intro Hr. injection Hr as <-. apply fresh_run; assumption.
Qed.
End lin3s14_ffast.
