From BusyCoq Require BB62.
From L3 Require lin3c4_cdiv lin3e0_fastphi lin3e1b_fastphi2 lin3e1b_sim8 lin3e1b_sim9 lin3s10_core lin3s10_phi lin3s15_lift lin3s2_train lin3s3_ret lin3s4_iter lin3s5_chain lin3s5_vdesc lin3s9_chain lin3s9_flev lin3s9_fresh lin3s9_tok lin3s9_uo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s20_junc lin3e0_sim7 lin3s10_lm lin3s14_rmac2 lin3s14_rfdesc lin3s14_fb lin3s11_chain lin3t_round lin3k_phi lin3b2_fast lin3s13_fdacc lin3s22_once lin3e47_chain lin3e47_frame lin3s14_ffast lin3s14_fdesc lin3s7_blk lin3s7_child lin3s8_chain.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Ltac dmw rw := repeat first [progress rw | match goal with |- context [match ?x with _ => _ end] => destruct x end]; reflexivity.
Definition phiOptW (d : option (fam * N)) : option (list nat * tailT) :=
  match d with
  | Some (Fm, s) => if (famOKb Fm && N.leb s (lin3e0_fastphi.maxSNW Fm))%bool then Some (phiFNH Fm s) else None
  | None => None
  end.
Lemma phiOptW_eq d : phiOptW d = phiOpt d.
Proof. destruct d as [[Fm s]|]; [|reflexivity]. cbn [phiOptW phiOpt]. rewrite lin3s10_phi.phiFNC_eq, phiFNH_eq. reflexivity. Qed.
Definition mkvW (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (R' : list run) : lmv :=
  let dec := decodeW Dg T in
  let P := lin3s2_train.memP Dg in
  LMV n L0 Dg T R' (enc Dg) dec (phiOptW dec) P (lin3s9_uo.memOKQ P Dg).
Lemma mkvW_eq n L0 Dg T R' : mkvW n L0 Dg T R' = mkv n L0 Dg T R'.
Proof. unfold mkvW, mkv. rewrite phiOptW_eq. reflexivity. Qed.
Definition mklmvW (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkvW n L0 Dg T R')
        | None => None
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmvW_eq c : mklmvW c = mklmv c.
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvW, mklmv. dmw ltac:(rewrite ?mkvW_eq). Qed.
Definition mklmvSW (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7R RR with
      | Some (Dg, T, _ :: _ :: _) =>
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some R' => Some (mkvW n L0 Dg T R')
        | None => None
        end
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmvSW_eq c : mklmvSW c = mklmvS c.
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvSW, mklmvS. dmw ltac:(rewrite ?mkvW_eq). Qed.
Definition try_jump9W (v : lmv) : option (rcfg * N) :=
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
Lemma try_jump9W_eq v : try_jump9W v = try_jump9_v v.
Proof. unfold try_jump9W, try_jump9_v. cbv zeta. dmw ltac:(rewrite ?lin3s10_core.choose8C_eq). Qed.
Definition at_lm9W (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match try_jump9W v with
  | Some r => Some r
  | None => match try_round (vn v) (vL0 v) (vX v) (vT v) (vR v) with
            | Some r => Some r
            | None => lin3e1b_sim8.try_sweep (vn v) (vL0 v) (vX v) (vT v) (vR v)
            end
  end.
Lemma at_lm9W_eq v c : at_lm9W v c = at_lm9_v v c.
Proof. unfold at_lm9W, at_lm9_v. rewrite try_jump9W_eq. reflexivity. Qed.
Definition m9LW (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvW c with
      | Some v => match at_lm9W v c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
      | None => None
      end
    else None
  | _ => None
  end.
Lemma m9LW_eq x : m9LW x = m9L x.
Proof.
  destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold m9LW, m9L. rewrite mklmvW_eq.
  destruct Z; [|reflexivity]. destruct (len2 LL); [|reflexivity]. destruct (mklmv _) as [v|]; [|reflexivity].
  rewrite at_lm9W_eq. reflexivity.
Qed.
Definition liftLRW (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvSW c with
      | Some v => if guard v then match g v c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end else None
      | None => None
      end
    else None
  end.
Lemma liftLRW_eq g g' guard x : (forall v c, g' v c = g v c) -> liftLRW g' guard x = lin3s15_lift.liftLR g guard x.
Proof.
  intro H. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold liftLRW, lin3s15_lift.liftLR. rewrite mklmvSW_eq.
  destruct (len2 LL); [|reflexivity]. destruct (mklmvS _) as [v|]; [|reflexivity]. rewrite H. reflexivity.
Qed.
Definition try_iterW (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vR v with
  | (S0, G) :: Rt =>
    match lin3s4_iter.itl lin3s4_iter.maxIter (vX v) (vT v) G 0 0 with
    | (Z, T', k, u) =>
      if Nat.leb 2 k then
        Some (lm_out (vL0 v) (vn v + 3 * N.of_nat k) Z T' (pushn S0 (G - N.of_nat u) Rt), N.of_nat k)
      else None
    end
  | _ => None
  end.
Definition try_iterVW (v : lmv) (c : rcfg) : option (rcfg * N) := if wordShort_v v then try_iterW v c else None.
Lemma try_iterVW_eq v c : try_iterVW v c = try_iterV_v v c.
Proof.
  unfold try_iterVW, try_iterV_v, try_iterW, try_iter_v. destruct (wordShort_v v); [|reflexivity].
  destruct (vR v) as [|[[] G] Rt]; [reflexivity| |reflexivity]. rewrite lin3s10_core.itlC_eq. reflexivity.
Qed.
Definition flevelB10W (q : nat) (T : tailT) (s : N) : option N :=
  if (tail_eqb T tE || tail_eqb T t1)%bool then
    match lin3s9_fresh.findp 64 1 q with
    | Some p =>
      if (s =? 2 * lin3e0_fastphi.LpF q - 2)%N then Some (lin3s9_fresh.freshB q p)
      else Some (lin3s5_vdesc.usedWQ (FO q T) s s + lin3s9_flev.cF q p)%N
    | None => flevelB6 q T s
    end
  else flevelB6 q T s.
Lemma flevelB10W_eq q T s : flevelB10W q T s = flevelB10 q T s.
Proof.
  unfold flevelB10W, flevelB10. destruct (_ || _)%bool; [|reflexivity]. destruct (lin3s9_fresh.findp 64 1 q); [|reflexivity].
  destruct (s =? _)%N; [reflexivity|]. rewrite lin3s10_core.usedWQC_eq. reflexivity.
Qed.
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
Definition fastRestW (f q : nat) (T : tailT) (G0 A : N) : option (nat * N * N * N) :=
  if (Nat.leb 2 q && Nat.leb (q - 1) f && tailOK T)%bool then
    match freshDN f q (N.of_nat q) with
    | Some Dz =>
      let tot := (A + Z.to_N (Z.of_N (geoN q) + Dz))%N in
      if (tot <=? G0)%N then Some (1%nat, fresh 1, 2%N, tot) else None
    | None => None
    end
  else None.
Lemma fastRestW_eq f q T G0 A : fastRestW f q T G0 A = fastRest f q T G0 A.
Proof. unfold fastRestW, fastRest. rewrite freshDN_eq. exact eq_refl. Qed.
Definition fdescFW (fuel q : nat) (T : tailT) (s n G0 A : N) : nat * N * N * N :=
  match fuel with
  | O => (q, s, n, A)
  | S f =>
    if Nat.leb 2 q then
      match flevelB10W q T s with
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
Lemma fdescFW_eq fuel q T s n G0 A : fdescFW fuel q T s n G0 A = fdescF fuel q T s n G0 A.
Proof.
  destruct fuel as [|f]; [exact eq_refl|]. cbn [fdescFW fdescF]. rewrite flevelB10W_eq.
  destruct (Nat.leb 2 q); [|exact eq_refl]. destruct (flevelB10 q T s) as [b|]; [|exact eq_refl].
  destruct (A + b <=? G0)%N; [|exact eq_refl]. rewrite fastRestW_eq. exact eq_refl.
Qed.
Definition fdesc_outFW (v : lmv) (G : N) (Rt : option (list run)) : option (rcfg * list litem) :=
  match vdec v with
  | Some (FO q Tq, s) =>
    if ((2 <=? q)%nat && (s <=? 2 * lin3e0_fastphi.LpF q)%N && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FO q Tq) s)))%bool then
      match fdescFW q q (vT v) s (vn v) G 0%N with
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
Lemma fdesc_outFW_eq v G Rt : fdesc_outFW v G Rt = fdesc_outF v G Rt.
Proof.
  unfold fdesc_outFW, fdesc_outF. destruct (vdec v) as [[[P T'|q Tq|P|P] s]|]; try exact eq_refl.
  rewrite fdescFW_eq. destruct (_ && _ && _)%bool; [|exact eq_refl].
  destruct (fdescF q q (vT v) s (vn v) G 0%N) as [[[q' s'] n'] A']. rewrite lin3s10_phi.phiONC_eq. exact eq_refl.
Qed.
Definition try_fdescFW (v : lmv) (c : rcfg) : option (rcfg * list litem) :=
  if (tail_eqb (vT v) tE || tail_eqb (vT v) t1)%bool then
  match vR v with
  | (S0, G) :: Rt => fdesc_outFW v G (Some Rt)
  | [] => fdesc_outFW v (N.shiftl 1 (N.of_nat (2 * length (vDg v) + 8))) None
  | _ => None
  end
  else None.
Lemma try_fdescFW_eq v c : try_fdescFW v c = try_fdescF v c.
Proof.
  unfold try_fdescFW, try_fdescF. destruct (_ || _)%bool; [|exact eq_refl].
  destruct (vR v) as [|[[] G] Rt]; rewrite ?fdesc_outFW_eq; exact eq_refl.
Qed.
Definition fdescLRW (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvSW c with
      | Some v => if len3 v then match try_fdescFW v c with Some (c1, ZL1) => Some (((c1, Z), ZL1 ++ ZL), 0%N) | None => None end
                  else None
      | None => None
      end
    else None
  end.
Lemma fdescLRW_eq x : fdescLRW x = lin3s15_lift.fdescLR x.
Proof.
  destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold fdescLRW, lin3s15_lift.fdescLR. rewrite mklmvSW_eq.
  destruct (len2 LL); [|exact eq_refl]. destruct (mklmvS _) as [v|]; [|exact eq_refl]. rewrite try_fdescFW_eq. exact eq_refl.
Qed.
Definition fdescBlW (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvW c with
      | Some v => match try_fdescFW v c with
                  | Some (c1, [t; LRuns l]) => Some (((c1, []), t :: LRuns l :: ZL), 0%N)
                  | _ => None
                  end
      | None => None
      end
    else None
  | _ => None
  end.
Lemma fdescBlW_eq x : fdescBlW x = fdescBl x.
Proof.
  destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold fdescBlW, fdescBl. rewrite mklmvW_eq.
  destruct Z; [|exact eq_refl]. destruct (len2 LL); [|exact eq_refl]. destruct (mklmv _) as [v|]; [|exact eq_refl].
  rewrite try_fdescFW_eq. exact eq_refl.
Qed.
Definition genStepW (F : fam) (s : N) (f : option lin3s7_child.fstate) (n : N) (R : list run) (Z : list titem) : option sst :=
  if len4 R then
    match lin3c4_cdiv.chOD F f R with
    | Some (inc, F2, s2, f2, R2) => Some (F2, s2, Some f2, (n + inc)%N, R2, Z, 1%nat)
    | None =>
      if cstepG R then
        match lin3s9_chain.cstepStep3G lin3s5_chain.fuH lin3s5_chain.fuR F s R with
        | Some (inc, _, F2, s2, R2) => Some (F2, s2, lin3s8_chain.anaC F2 s2, (n + inc)%N, R2, Z, 1%nat)
        | None => None
        end
      else None
    end
  else
    match unfold1 Z with
    | Some (rs, Z1) => Some (F, s, f, n, R ++ rs, Z1, 0%nat)
    | None => None
    end.
Lemma genStepW_eq F s f n R Z : genStepW F s f n R Z = genStep F s f n R Z.
Proof.
  unfold genStepW, genStep. destruct (len4 R); [|exact eq_refl]. rewrite lin3s10_core.chOC_eq, lin3c4_cdiv.chOD_eq.
  destruct (lin3s8_chain.chO F f R) as [[[[[inc F2] s2] f2] R2]|]; [exact eq_refl|].
  destruct (cstepG R); [|exact eq_refl]. rewrite lin3s10_core.cstepStep3GC_eq.
  destruct (lin3s9_chain.cstepStep3G _ _ F s R) as [[[[[inc x] F2] s2] R2]|]; [|exact eq_refl].
  rewrite lin3s10_core.anaCC_eq. exact eq_refl.
Qed.
Definition sstepW (F : fam) (s : N) (f : option lin3s7_child.fstate) (n : N) (R : list run) (Z : list titem) : option sst :=
  match Z, R with
  | TReg p0 M :: Z', [] =>
    match f with
    | Some f0 =>
      let k := Nat.min (M - 1) (p0 - 1) in
      match (if Nat.leb 1 k then trainStepW F f0 p0 k else None) with
      | Some (inc, F2, s2, f2) => Some (F2, s2, Some f2, (n + inc)%N, [], TReg (p0 - k) (M - k) :: Z', 1%nat)
      | None =>
        match unfold1 Z with
        | Some (rs, Z1) => match unfold1 Z1 with Some (rs2, Z2) => Some (F, s, f, n, rs ++ rs2, Z2, 0%nat) | None => None end
        | None => None
        end
      end
    | None => None
    end
  | TReg p0 M :: Z', [(S0, G); (S1, six)] =>
    if ((six =? 6)%N && (G =? 6 * lin3e0_fastphi.LpF (S p0))%N)%bool
    then Some (F, s, f, n, [], TReg (S p0) (S M) :: Z', 0%nat)
    else genStepW F s f n R Z
  | _, _ => genStepW F s f n R Z
  end.
Lemma sstepW_eq F s f n R Z : sstepW F s f n R Z = sstep F s f n R Z.
Proof.
  unfold sstepW, sstep.
  repeat match goal with |- context [genStepW ?a ?b ?c ?d ?e ?g] => rewrite (genStepW_eq a b c d e g) end.
  destruct Z as [|[r|p0 M] Z']; try exact eq_refl.
  destruct R as [|r1 R1]; [|exact eq_refl]. destruct f as [f0|]; [|exact eq_refl]. cbv zeta. rewrite trainStepW_eq. exact eq_refl.
Qed.
Fixpoint chainLoopSW (fu fc fuel : nat) (F : fam) (s : N) (f : option lin3s7_child.fstate) (n : N) (R : list run) (Z : list titem)
  (st : nat) : fam * N * N * list run * list titem * nat :=
  match fuel with
  | O => (F, s, n, R, Z, st)
  | S fl =>
    match Z with
    | [] => let '(F', s', n', R', st') := lin3s9_chain.chainLoop9 fu fc fl F s f n R st in (F', s', n', R', [], st')
    | _ =>
      match sstepW F s f n R Z with
      | Some (F2, s2, f2, n2, R2, Z2, d) => chainLoopSW fu fc fl F2 s2 f2 n2 R2 Z2 (d + st)
      | None => (F, s, n, R, Z, st)
      end
    end
  end.
Lemma chainLoopSW_eq fu fc fuel : forall F s f n R Z st,
  chainLoopSW fu fc fuel F s f n R Z st = chainLoopS fu fc fuel F s f n R Z st.
Proof.
  induction fuel as [|fl IH]; intros F s f n R Z st; [exact eq_refl|]. cbn [chainLoopSW chainLoopS].
  rewrite sstepW_eq. destruct Z as [|z Z'].
  - rewrite lin3s10_core.chainLoop9C_eq. exact eq_refl.
  - destruct (sstep F s f n R (z :: Z')) as [[[[[[[F2 s2] f2] n2] R2] Z2] d]|]; [apply IH|exact eq_refl].
Qed.
Definition chainSvW (v : lmv) : smac := fun sc =>
  let '(c, Z) := sc in
    if (rshortF 64 (vR v) && tail_eqb (vT v) tE)%bool then
    match vdec v with
    | Some (Fm, sm) =>
      if (famOKb Fm && (sm <=? lin3e0_fastphi.maxSNW Fm)%N &&
          list_nat_eqb (vDg v) (fst (phiv (vphi v) Fm sm)) && tail_eqb (vT v) (snd (phiv (vphi v) Fm sm)))%bool then
        match chainLoopSW lin3s5_chain.fuH lin3s5_chain.fuR lin3s5_chain.fuK Fm sm (lin3s8_chain.anaC Fm sm) (vn v) (vR v) Z 0 with
        | (F', s', n', R', Z', O) => None
        | (F', s', n', R', Z', S _) =>
          let PS := lin3e1b_fastphi2.phiFNW2 F' s' in Some ((lm_out (vL0 v) n' (enc (fst PS)) (snd PS) R', Z'), 0%N)
        end
      else None
    | None => None
    end
    else None.
Lemma chainSvW_eq v sc : chainSvW v sc = chainSv v sc.
Proof.
  destruct sc as [c Z]. unfold chainSvW, chainSv. destruct (_ && _)%bool; [|exact eq_refl].
  destruct (vdec v) as [[Fm sm]|]; [|exact eq_refl]. destruct (_ && _ && _ && _)%bool; [|exact eq_refl].
  rewrite chainLoopSW_eq, lin3s10_core.anaCC_eq.
  destruct (chainLoopS _ _ _ Fm sm _ (vn v) (vR v) Z 0) as [[[[[F' s'] n'] R'] Z'] [|st]]; [exact eq_refl|].
  cbv zeta. rewrite lin3s10_phi.phiFNC_eq. exact eq_refl.
Qed.
Definition liftSLvW (g : lmv -> smac) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvSW c with
      | Some v => match g v (c, Z) with Some ((c', Z'), k) => Some (((c', Z'), ZL), k) | None => None end
      | None => None
      end
    else None
  end.
Lemma liftSLvW_eq g g' x : (forall v sc, g' v sc = g v sc) -> liftSLvW g' x = liftSLv g x.
Proof.
  intro H. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold liftSLvW, liftSLv. rewrite mklmvSW_eq.
  destruct (len2 LL); [|exact eq_refl]. destruct (mklmvS _) as [v|]; [|exact eq_refl]. rewrite H. exact eq_refl.
Qed.
Definition juncTW (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    if smallRuns Z then
      let c2 := appR c (matI Z) in
      let '(_, LL, _, _) := c in
      if len2 LL then
        match mklmvW c2 with
        | Some v => match try_junc_v2 v c2 with Some (c', k) => Some (((c', []), ZL), k) | None => None end
        | None => None
        end
      else None
    else None
  end.
Lemma juncTW_eq x : juncTW x = juncT x.
Proof. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold juncTW, juncT. rewrite mklmvW_eq. exact eq_refl. Qed.
Lemma orF_ext m1 m2 m1' m2' x : m1' x = m1 x -> m2' x = m2 x -> orF m1' m2' x = orF m1 m2 x.
Proof. intros H1 H2. unfold orF. rewrite H1, H2. exact eq_refl. Qed.
Lemma fo_ext m m' x : m' x = m x -> fo m' x = fo m x.
Proof. intro H. unfold fo. rewrite H. exact eq_refl. Qed.
Definition e_m9W : lsmac := orF m9LW (orF (liftLRW at_lm9W atG) (orF lin3s15_lift.fbLR m9fbL)).
Lemma e_m9W_eq x : e_m9W x = e_m9 x.
Proof.
  unfold e_m9W, e_m9. apply orF_ext; [apply m9LW_eq|]. apply orF_ext; [|exact eq_refl].
  unfold lin3s15_lift.m9LR. apply liftLRW_eq. exact at_lm9W_eq.
Qed.
Definition entW (vmin : nat) (j : N) : lsmac :=
  if (j =? 99)%N then fo e_m9W else if (j =? 302)%N then fo e_m9W else if (j =? 499)%N then fo e_m9W else if (j =? 332)%N then fo e_m9W
  else if (j =? 418)%N then fo (liftLRW try_iterVW iterG)
  else if (j =? 407)%N then fo (liftSLvW chainSvW) else if (j =? 1407)%N then fo (liftSLvW chainSvX)
  else if (j =? 25)%N then fo juncTW else if (j =? 425)%N then fo juncTW
  else if (j =? 300)%N then fo (orF fdescLRW fdescBlW)
  else ent vmin j.
Lemma entW_eq vmin j x : entW vmin j x = ent vmin j x.
Proof.
  unfold entW, ent.
  destruct (j =? 99)%N; [apply fo_ext, e_m9W_eq|]. destruct (j =? 302)%N; [apply fo_ext, e_m9W_eq|].
  destruct (j =? 499)%N; [apply fo_ext, e_m9W_eq|]. destruct (j =? 332)%N; [apply fo_ext, e_m9W_eq|].
  destruct (j =? 418)%N eqn:E418.
  { apply N.eqb_eq in E418. subst j. cbn. apply fo_ext. unfold iterT. apply liftLRW_eq. exact try_iterVW_eq. }
  destruct (j =? 407)%N eqn:E407.
  { apply N.eqb_eq in E407. subst j. cbn. apply fo_ext. unfold chainT. apply liftSLvW_eq. exact chainSvW_eq. }
  destruct (j =? 1407)%N eqn:E1407.
  { apply N.eqb_eq in E1407. subst j. cbn. apply fo_ext. unfold chainXT. apply liftSLvW_eq. intros v sc. exact eq_refl. }
  destruct (j =? 25)%N eqn:E25.
  { apply N.eqb_eq in E25. subst j. cbn. apply fo_ext, juncTW_eq. }
  destruct (j =? 425)%N eqn:E425.
  { apply N.eqb_eq in E425. subst j. cbn. apply fo_ext, juncTW_eq. }
  destruct (j =? 300)%N eqn:E300.
  { apply N.eqb_eq in E300. subst j. cbn. apply fo_ext. apply orF_ext; [apply fdescLRW_eq|apply fdescBlW_eq]. }
  exact eq_refl.
Qed.
