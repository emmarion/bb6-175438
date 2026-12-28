(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen c7_to_z04_vdsum d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb d27_to_s14_ffast e0_to_e0_fastphi
 e12_to_e12_place e136_to_e608_balance e17_to_e54_endl e1b_to_e1b_sim8 e21_to_e196_balance e35_to_e702_origin e37_to_e127_toti e47_to_s17_sim e4_to_s17_fast
 e50_to_e54_e3end e50_to_e87_run e54_to_e90_res e74_to_e96_ind e78_to_e89_e83 e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi r2_to_r6_sym r_to_t_count
 s14_to_zh_engine.
From L3 Require lin3z09_reg.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e44_reach.
Lemma zeros_blank k : [S0]^^k *> 0inf = 0inf.
Proof.
  induction k as [|k IH]; [reflexivity|]. cbn [lpow app Str_app]. rewrite IH. symmetry. apply const_unfold.
Qed.
End lin3e44_reach.

Module lin3e451_pairs.
Import lin3e26_step lin3e35_kap lin3e36_res lin3e36_resK lin3e30_gen lin3e78_old lin3e79_pop lin3e16_res lin3e35_hcr.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition residual ka a r l :=
 resN l (map (lin3e78_old.chk ka) (seq (i0K ka+a) r)).
Lemma pair_suffix ka l k a r : 3<=ka ->
 resN l (map (lin3e78_old.chk ka) (seq (i0K ka+a) (2*k+r)))=
 resS26 (residual ka (a+2*k) r l) (chks (P0K ka) (dK ka) (G0K ka) a k).
Proof.
 intro H. revert a. induction k as [|k IH];intro a.
 - replace (a+2*0) with a by lia. reflexivity.
 - replace (2*S k+r) with (S (S (2*k+r))) by lia.
   cbn [seq map]. rewrite (proj1 (lin3e79_pop.chk_shift ka a H)).
   replace (S (i0K ka+a)) with (i0K ka+S a) by lia.
   rewrite (proj1 (lin3e79_pop.chk_shift ka (S a) H)).
   replace (S (i0K ka+S a)) with (i0K ka+S (S a)) by lia.
   cbn [resN chks chk6 resS26]. rewrite IH.
   replace (a+2*S k) with (S (S a)+2*k) by lia. reflexivity.
Qed.
End lin3e451_pairs.

Module lin3e452_exit.
Import lin3e12_place lin3e35_wok lin3e26_step Znumtheory Zpow_facts lin3e35_size lin3e37_lean lin3r_rules lin3r_round lin3t_round lin3k_phi
 lin3d25_train lin3d27_death lin3e13_turn lin3e19_cert lin3e35_kap lin3e35_cst lin3e36_deb lin3e35_hcr lin3e36_res lin3e21_res lin3e9_unit
 lin3c3_marker lin3b1_jump lin3e19_cycle lin3e16_turn lin3e89_climb.
Local Open Scope Z_scope.
Section EndPair.
Variable ka : nat.
Hypothesis K : (3<=ka)%nat.
Notation P0 := (P0K ka).
Notation P := (PK ka).
Notation kc := (lin3e36_res.kcK ka).
Notation c1 := (c1Z P0 (dK ka) kc).
Notation kp := (kpZ P0 kc).
Definition plain_return l (X:N) (g:nat) Z :=
 ls l [2%nat;N.to_nat X] {{C}}>
 [S1] *> [S0]^^(6*Lp P+2) *> trainR (dtr P) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> Z).
Theorem direct_place k0 j Wa rhoa na Wb rhob nb l xm x0 X0 Ktop r0 Z g :
 ResOK P0 c1 kp kc k0 j xm x0 [(Wa,rhoa,na,Wb,rhob,nb)] ->
 (2<=X0)%N -> 30*(Z.of_N X0-6)=L30 P0 c1 kp kc x0 ->
 R30 P0 c1 kp kc (debc P0) x0=30*(UKKv ka+Z.of_nat g) ->
 Forall (le 2) Ktop ->
 rs (tl0 (lin3w_episodes.fw Ktop [Tp])) r0=[S0]^^(N.to_nat (X0-2)) *> Z ->
 exists X, (2<=X)%N /\ 30*(Z.of_N X-6)=L30 P0 c1 kp kc (Z.of_nat rhoa) /\
 lin3w_wipe.CHr (resL (resL l nb Wb) na Wa) Ktop [Tp] r0 -[tm]->+ plain_return l X g Z.
Proof.
 intros (Ca & Cb & Erb & Era & _ & A & B & Win & _) HX EL G F R.
 destruct (e19_cert P0 (hK ka) (clK ka) c1 kp kc (hl_K ka K) (crK ka)
   (res_K ka K) ltac:(pose proof (P0_ge ka K);lia) (debB_K ka K)
   k0 j _ _ _ _ _ _ Ca Cb Erb A B Win) as (ct & s & n & Ch & S1).
 destruct (arrival30 P0 c1 kp kc (debc P0) _ _ _ _ _ _ _ _ _ _ Ca Cb Erb Ch S1)
   as (_ & O & L).
 destruct Ca as (Wa0 & H & _ & E). destruct Cb as (Wb0 & _).
 set (d:=Z.of_N X0-2-4-Z.of_nat (usedF (FE (S P0) tE) rhoa rhoa)-
   Z.of_nat (lin3m2_ahalf.cOv (S P0))-Z.of_nat (debc P0)-U16 P0).
 pose proof (r0_30 P0 c1 kp kc (debc P0) x0 rhoa s (Z.of_N X0) d Era H E EL O S1 eq_refl) as D.
 change (30*(d-Z.of_N (bOf (S P) s))=R30 P0 c1 kp kc (debc P0) x0) in D. rewrite G in D.
 assert (U:UKKv ka=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by exact (UK_K ka K).
 assert (Pos:0<=d) by (clear -D U;pose proof (LpN_lin P);unfold PK in *;lia).
 pose proof (placeB_K ka s (Z.to_N d) g K S1 ltac:(lia)) as Pl.
 set (g2:=Z.to_nat (d+U16 P0)).
 assert (Y:0<=U16 P0) by exact (hu_K ka K).
 rewrite <- (Nat2N.id rhob) in Wb0.
 destruct (e16_turn P0 Wa rhoa na Wb (N.of_nat rhob) (N.of_nat (3*rhoa+na+2)) nb ct
    (S P) s 4 n (debc P0) l [] Ktop [Tp] r0 g2 (N.to_nat (Z.to_N d)) Z F eq_refl Wa0 Wb0 H
    (Nat2N.id _) Ch S1) as (_ & _ & _ & Go).
 - change (U16 P0<=Z.of_nat g2). unfold g2. lia.
 - change (Z.of_nat (N.to_nat (Z.to_N d))=Z.of_nat g2-U16 P0). unfold g2. lia.
 - rewrite R. f_equal. f_equal. unfold g2,d in *. lia.
 - set (nn:=(n+3+N.of_nat nb)%N).
   pose proof (e12_placeB P s nn _ _ l Z ltac:(unfold PK;lia) Pl) as Step.
   replace (N.to_nat nn) with (N.to_nat n+(3+nb))%nat in Step by (unfold nn;lia).
   rewrite Nat2N.id in Step. exists (6+3*s+nn)%N.
   split;[lia|]. split;[unfold nn;lia|]. unfold plain_return.
   replace (N.to_nat (6+3*s+nn)) with (6+3*N.to_nat s+(N.to_nat n+(3+nb)))%nat by (unfold nn;lia).
   exact (progress_trans _ _ _ _ Go Step).
Qed.
End EndPair.
End lin3e452_exit.

Module lin3e130_cy.
Import lin3r_rules lin3e15_psi lin3e17_any lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e93_hd0 lin3e93_sweep lin3e107_cons
 lin3e107_cfold.
Local Open Scope Z_scope.
Theorem frontierCS (obj : side -> side) (len : nat) s k Hd q Iv (T : Z) : StepOKC s obj len (k, Hd, q, Iv) ->
  (T mod 4 = 0)%Z -> (T <= Iv)%Z -> (12 * Z.of_nat q <= T + hv Hd * p4 (S q))%Z ->
  forall W G, Rep s W G -> forall l n, exists Z n' c, okG Z /\ (1 <= idx Z)%N /\ length Z = q /\ (Eh Hd Z = T - Z.of_nat c)%Z /\ (c <= 12 * q)%nat /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj 0inf) -[tm]->* cfgK k Hd Z l n' 0inf /\
    (Z.of_nat (n' + cl k Hd Z) + Eh Hd Z = Z.of_nat (n + clS s W + N.to_nat G + len) + Iv)%Z.
Proof.
  intros HS HT HI HL W G HR l n. destruct (HS W G HR l n 0inf) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  pose proof HR1 as (Hne & LW & HH & HE). cbn [cfgS clS] in R1, Q1. rewrite lin3e44_reach.zeros_blank in R1. rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
  destruct (Eh4 Hd W1) as [a Ea].
  set (m := Z.to_nat (a - T / 4)).
  assert (EW : (Ew W1 = Eh Hd W1 + hv Hd * 4 ^ Z.of_nat (S q))%Z) by (unfold Eh; rewrite LW; lia).
  destruct (jump_any (isV k) (kT k) Hd m W1 HH (inOK_k k W1 Hne) Hne ltac:(lia)) as (j & Ej & Lj & _ & RJ).
  set (X := itw j W1) in *. assert (HXne : X <> []) by exact (ne_len' W1 _ Hne Lj).
  assert (HE12 : (12 * Z.of_nat (length X) <= Ew X)%Z) by lia.
  destruct (norm_run (isV k) (kT k) Hd X l (3 * j + n1) 0inf HH (inOK_k k X HXne) HXne HE12) as (RN & A & B & C & D & E & F & _).
  set (t := tnorm (3 * length X) X) in *. set (Zf := itw t X) in *.
  assert (CJ : (3 * j + n1 + cl k Hd X = n1 + cl k Hd W1 + 4 * m)%nat).
  { pose proof (conserve_K k Hd W1 n1 ([S0]^^(4 * m)) k Hd X (3 * j + n1) [] (fun l0 r0 => RJ l0 n1 r0)) as CQ.
    rewrite len_p1 in CQ. cbn [length] in CQ. lia. }
  assert (CN : (3 * t + (3 * j + n1) + cl k Hd Zf = 3 * j + n1 + cl k Hd X + ckW X Zf)%nat).
  { pose proof (conserve_K k Hd X (3 * j + n1) ([S0]^^(ckW X Zf)) k Hd Zf (3 * t + (3 * j + n1)) []
                  (fun l0 r0 => proj1 (norm_run (isV k) (kT k) Hd X l0 (3 * j + n1) r0 HH (inOK_k k X HXne) HXne HE12))) as CQ.
    rewrite len_p1 in CQ. cbn [length] in CQ. lia. }
  exists Zf, (3 * t + (3 * j + n1))%nat, (ckW X Zf).
  split; [exact A|]. split; [exact B|]. split; [lia|]. split; [unfold Eh; rewrite D, C, Lj, LW; lia|]. split; [lia|]. split.
  - eapply evstep_trans; [exact R1|]. unfold cfgK.
    pose proof (RJ l n1 0inf) as RJ'. rewrite lin3e44_reach.zeros_blank in RJ'. eapply evstep_trans; [exact RJ'|].
    rewrite lin3e44_reach.zeros_blank in RN. exact RN.
  - unfold Eh in *. rewrite D, C, Lj, LW in *. lia.
Qed.
End lin3e130_cy.

Module lin3e608_exact.
Import Individual62 lin3r_rules lin3b1_jump lin3e105_tw lin3e107_cfold lin3e130_cy lin3e50_sweep lin3e82_word lin3e87_free lin3e91_sweep lin3e96_ind
 lin3e608_balance lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem marker_exact m s0 obj len h P If W G n0 :
  Rep s0 W G -> StepOKC s0 obj len (KV,[h],P,If) -> (h<=1)%nat -> (2<=P)%nat ->
  12*Z.of_nat P+3<=If+Z.of_nat h*p4 (S P) ->
  exists c1, cfgS s0 W (Lpin m) n0 ([S0]^^(N.to_nat G) *> obj 0inf) -[tm]->+
    swCfg m (SwO P 1 c1) /\ swForm (SwO P 1 c1) /\
    Z.of_N (aO 1 c1) = Z.of_nat (n0+clS s0 W+N.to_nat G+len) + If + p4 (S P) -4*Z.of_nat P-1.
Proof.
  intros HR HS Hh HP H1.
  set (T := (4 * (If / 4))%Z).
  pose proof (Z.mod_pos_bound If 4 ltac:(lia)) as HB.
  assert (HT4 : (T mod 4 = 0)%Z) by (unfold T; rewrite Z.mul_comm; apply Z.mod_mul; lia).
  assert (HTle : (T <= If)%Z) by (unfold T; lia).
  assert (HL : (12 * Z.of_nat P <= T + hv [h] * p4 (S P))%Z) by (cbn [hv]; lia).
  destruct (frontierCS obj len s0 KV [h] P If T HS HT4 HTle HL W G HR (Lpin m) n0) as (Z & n' & c & A & B & C & D & E & R & Q).
  rewrite (endV h Z P (Lpin m) n' 0inf A C Hh) in R.
  destruct (sOf_lb h Z P A C Hh) as [SL SU]. rewrite p4_eq in *.
  set (s := sOf h P Z) in *.
  assert (Hs2 : (2 <= s)%N) by (unfold s, sOf; destruct (h =? 1)%nat; (clear - B HB HP HT4 SU T s;lia)).
  set (c1 := (3 * s + N.of_nat n' - 3)%N).
  assert (F : rden (FVO P, s, N.of_nat n') (Lpin m) 0inf -[tm]->+ rden (FVO P, 1%N, c1) (Lpin m) 0inf).
  { apply free_to; [cbn [famOK]; (clear - HB HP;lia)|exact SU|(clear - HB Hs2 s;lia)|unfold c1; (clear - HB HP HT4 Hs2 T s;lia)]. }
  exists c1.
  split; [exact (evstep_progress_trans _ _ _ _ R F)|].
  assert (Ea : Z.of_N (aO 1 c1) = 4 + 3 * Z.of_N s + Z.of_nat n') by (unfold aO,c1;(clear - HB HP HT4 Hs2 T s;lia)).
  split.
  - cbn [swForm]. split; [exact HP|]. split; [(clear - HB;lia)|].
    assert (0 < 4 ^ Z.of_nat (S P))%Z by (apply Z.pow_pos_nonneg; (clear - HB HP;lia)). lia.
  - pose proof (cancel_head h Z P A C Hh HP) as U. rewrite p4_eq in U. fold s in U. clear - Ea HB HP HT4 Hs2 Q T U c1 s;lia.
Qed.
End lin3e608_exact.

Module lin3c6_eng.
Import lin3r_rules lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret lin3s11_tape lin3s14_ltape lin3s14_lmove lin3s17_sim lin3s17_place lin3s21_fold.
Definition evm (f : lscfg -> option (lscfg * nat)) : lsmac := fun x => match f x with Some (y, _) => Some (y, 0%N) | None => None end.
Lemma evm_sound f : (forall x y k, f x = Some (y, k) -> sdenL x -[tm]->* sdenL y) -> LSound (evm f).
Proof.
  intros Hf x y k. unfold evm. destruct (f x) as [[y' k']|] eqn:E; [|discriminate]. intro H. injection H as <- <-.
  apply ev_LB. exact (Hf _ _ _ E).
Qed.
Definition placeOutT (P : nat) (Y g : N) (L0 Rt : list run) (Z : list titem) : lscfg :=
  (((C, stackN [2; Y]%N ++ L0, S1, [(S0, (6 * LpN P + 2)%N); (S1, 6%N)]),
    TReg (P - 1) (P - 1) :: TRun (S0, 6%N) :: TRun (S1, 12%N) :: TRun (S0, 1%N) :: TRun (S1, 2%N) :: finT foldMin (foldR foldMin ((S0, g) :: Rt) Z)), []).
Lemma placeT_den P Y g L0 Rt Z :
  sdenL (placeOutT P Y g L0 Rt Z) = sdenL (((C, stackN [2; Y]%N ++ L0, S1, placeRuns P g Rt), Z), []).
Proof.
  unfold placeOutT. rewrite !sdenL_eq. f_equal. f_equal.
  cbn [matI]. rewrite finT_mat, foldR_mat, <- !den_app. f_equal.
  unfold placeRuns. rewrite regF_ok. cbn [app]. rewrite <- !app_assoc. cbn [app]. reflexivity.
Qed.
End lin3c6_eng.

Module lin3z09_h2.
(* Over the word map lin3z09_blkw.blkY (constant work per letter). *)
Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_frame lin3s14_lmove lin3s10_lm lin3r_rules lin3t_round lin3k_phi lin3e47_frame lin3s14_ffast lin3s7_blk.
Set Warnings "-abstract-large-number".
Import lin3e47_fast lin3z09_blkw lin3z09_reg.
Lemma phiOY_digits P s : phiOY P s =
  if (s =? 0)%N then (2 :: 2 :: dg (blkY P (lin3e0_fastphi.LpF P - 1)) ++ [0])%nat
  else if (s <=? lin3e0_fastphi.LpF P)%N then (2 :: 1 :: dg (blkY P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkY P (s - lin3e0_fastphi.LpF P - 1)) ++ [0])%nat.
Proof. rewrite phiOY_ok, !blkY_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Definition phiFNH2 (Fm : fam) (s : N) : list nat * tailT :=
  match Fm with
  | FE P T => ((2 :: dgE P s [0])%nat, T)
  | FO P T => (phiOY P s, T)
  | FVE P => lin3e1b_fastphi2.phiVENW2 P s
  | FVO P => lin3e1b_fastphi2.phiVONW2 P s
  end.
Theorem phiFNH2_eq Fm s : phiFNH2 Fm s = lin3e1b_fastphi2.phiFNW2 Fm s.
Proof.
  destruct Fm as [P T|P T|P|P]; cbn [phiFNH2 lin3e1b_fastphi2.phiFNW2]; try reflexivity.
  - rewrite dgE_eq, <- blkY_eq. reflexivity.
  - rewrite phiOY_digits. reflexivity.
Qed.

Definition phiOptW2 (d : option (fam * N)) : option (list nat * tailT) :=
  match d with
  | Some (Fm, s) => if (famOKb Fm && N.leb s (lin3e0_fastphi.maxSNW Fm))%bool then Some (phiFNH2 Fm s) else None
  | None => None
  end.
Lemma phiOptW2_eq d : phiOptW2 d = phiOpt d.
Proof. destruct d as [[Fm s]|]; [|reflexivity]. cbn [phiOptW2 phiOpt]. rewrite phiFNH2_eq. reflexivity. Qed.
Definition mkvW2 (n : N) (L0 : list run) (Dg : list nat) (T : tailT) (R' : list run) : lmv :=
  let dec := decodeY Dg T in
  let P := lin3s2_train.memP Dg in
  LMV n L0 Dg T R' (enc Dg) dec (phiOptW2 dec) P (memY P Dg).
Lemma mkvW2_eq n L0 Dg T R' : mkvW2 n L0 Dg T R' = mkv n L0 Dg T R'.
Proof. unfold mkvW2, mkv. rewrite phiOptW2_eq, decodeY_eq, memY_eq. reflexivity. Qed.
Definition mklmvSW2 (c : rcfg) : option lmv :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parseRY RR with
      | Some (Dg, T, _ :: _ :: _) =>
        match strip (regR Dg T) RR with
        | Some R' => Some (mkvW2 n L0 Dg T R')
        | None => None
        end
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma mklmvSW2_eq c : mklmvSW2 c = mklmvS c.
Proof. destruct c as [[[q LL] s] RR]. unfold mklmvSW2, mklmvS. rewrite parseRY_eq. dmw ltac:(rewrite ?mkvW2_eq, ?regR_eq). Qed.
Definition liftSLvW2 (g : lmv -> smac) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvSW2 c with
      | Some v => match g v (c, Z) with Some ((c', Z'), k) => Some (((c', Z'), ZL), k) | None => None end
      | None => None
      end
    else None
  end.
Lemma liftSLvW2_eq g g' x : (forall v sc, g' v sc = g v sc) -> liftSLvW2 g' x = liftSLv g x.
Proof.
  intro H. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold liftSLvW2, liftSLv. rewrite mklmvSW2_eq.
  destruct (len2 LL); [|exact eq_refl]. destruct (mklmvS _) as [v|]; [|exact eq_refl]. rewrite H. exact eq_refl.
Qed.
Definition liftLRW2 (g : lmv -> rcfg -> option (rcfg * N)) (guard : lmv -> bool) : lsmac :=
  fun x => match x with
  | ((c, Z), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmvSW2 c with
      | Some v => if guard v then match g v c with Some (c', k) => Some (((c', Z), ZL), k) | None => None end else None
      | None => None
      end
    else None
  end.
Lemma liftLRW2_eq g g' guard x : (forall v c, g' v c = g v c) -> liftLRW2 g' guard x = lin3s15_lift.liftLR g guard x.
Proof.
  intro H. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR]. unfold liftLRW2, lin3s15_lift.liftLR. rewrite mklmvSW2_eq.
  destruct (len2 LL); [|reflexivity]. destruct (mklmvS _) as [v|]; [|reflexivity]. rewrite H. reflexivity.
Qed.
End lin3z09_h2.
