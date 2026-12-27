(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim d27_to_e65_tail d31_to_e16_pi d40_to_r20_jumpc
 e12_to_e40_clsx r13_to_s11_train r6_to_r20_mtab.
From L3 Require lin3e15_cross lin3z09_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3c1_cfdesc.
Import lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc.
Definition usedEndF4 (q : nat) (T : tailT) : nat :=
  cdiff (enc (phiOF q 0)) T
        (enc (1 :: 0 :: dg (lin3e1b_fastphi2.blkW2 q (lin3e0_fastphi.LpF q - 1)) ++ [0])%nat) T.
Lemma usedEndF4_eq q T : usedEndF4 q T = usedEndF q T.
Proof. unfold usedEndF4, usedEndF. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast. reflexivity. Qed.
End lin3c1_cfdesc.

Module lin3e11_left.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_sim.
Lemma LB_ev a b k : LB a b k -> a -[tm]->* b.
Proof. intros (t & _ & R). apply multistep_evstep_iff. exists t. exact R. Qed.
Lemma phiW_O q s : fst (lin3e1b_fastphi2.phiFNW2 (FO q t1) s) = phiO q (N.to_nat s).
Proof.
  rewrite lin3e1b_fastphi2.phiFNW2_eq. pose proof (phiFN_eq (FO q t1) (N.to_nat s)) as E.
  rewrite N2Nat.id in E. rewrite E. reflexivity.
Qed.
End lin3e11_left.

Module lin3s17_cross.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s7_blk lin3e9_unit lin3e15_ucls lin3e15_cross lin3s10_lm
 lin3s11_tape lin3s11_frame lin3s14_ltape lin3e11_left.
Local Open Scope N_scope.
Definition landW (A : Z) (c : ucl) (P : nat) (r : N) : option (list ps * bool) :=
  let Y := (A - 4 * Z.of_N (r / 4) + uD c)%Z in let Yn := Z.to_N Y in let w := lowW Yn P in
  let k := (P - length (uvi c))%nat in let u := firstn k w in
  if (r mod 4 =? ub c) && (RloG c P <=? r) && (0 <=? Y)%Z && (Yn mod 4 =? 0) && (Yn <? 2 * 4 ^ N.of_nat (S P)) &&
     pseq (skipn k w) (map unfz (uvi c)) && isS (okGS (u ++ uvi c)) && isS (okGS (u ++ uvo c))
  then Some (u, 4 ^ N.of_nat (S P) <=? Yn) else None.
Lemma landW_ok c P r u hb : landW (AP P) c P r = Some (u, hb) -> LandW c P r u hb.
Proof.
  unfold landW. cbv zeta. fold (Y1 P r).
  set (Y := (Y1 P r + uD c)%Z). set (Yn := Z.to_N Y). set (w := lowW Yn P).
  set (k := (P - length (uvi c))%nat).
  match goal with |- context [if ?b then _ else _] => destruct b eqn:H end; [|discriminate].
  intro E. injection E as <- <-.
  apply andb_prop in H as [H H7]. apply andb_prop in H as [H H6]. apply andb_prop in H as [H H5].
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2].
  apply andb_prop in H as [H0 H1].
  apply N.eqb_eq in H0. apply N.leb_le in H1. apply Z.leb_le in H2. apply N.eqb_eq in H3. apply N.ltb_lt in H4.
  apply pseq_ok in H5.
  apply (land_low c P r Yn (firstn k w) (map unfz (uvi c))); try assumption.
  - fold w. rewrite <- H5. symmetry. apply firstn_skipn.
  - apply length_map.
  - apply Tv_unfz.
  - unfold Yn. rewrite Z2N.id by exact H2. reflexivity.
  - exact (isS_okG _ H6).
  - exact (isS_okG _ H7).
Qed.
Definition crossRes : Type := (nat * list run * N * N * N * list run)%type.
Definition canonArrS (x : lscfg) : option (nat * N * N * N * list run * list run * list titem) :=
  match x with
  | ((c, Z), []) =>
    match mklmvS c with
    | Some v =>
      match vdec v, vR v with
      | Some (FO q t1, s), (S0, G) :: Rt =>
        if (tail_eqb (vT v) t1 && list_nat_eqb (vDg v) (fst (lin3e1b_fastphi2.phiFNW2 (FO q t1) s)))%bool
        then Some (q, s, vn v, G, vL0 v, Rt, Z) else None
      | _, _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma canonArrS_den x q s n G L0 Rt Z : canonArrS x = Some (q, s, n, G, L0, Rt, Z) ->
  sdenL x = cfgR (den L0 0inf) (N.to_nat n) (enc (phiO q (N.to_nat s)))
                 (tc t1 *> [S0]^^(N.to_nat G) *> den Rt (den (matI Z) 0inf)).
Proof.
  unfold canonArrS. destruct x as [[c Z0] ZL]. destruct ZL as [|zl ZL]; [|discriminate].
  destruct (mklmvS c) as [v|] eqn:E; [|discriminate].
  destruct (mklmvS_spec _ _ E) as [E0 EX]. specialize (EX (matI Z0)).
  pose proof (mklmv_den _ _ EX) as [D _].
  destruct (mklmv_inv _ _ E0) as (LL & RR & n0 & L00 & Dg & T & R' & -> & E1 & E2 & E3 & ->).
  cbn [vapp mkv vdec vR vT vDg vn vL0 vX] in *.
  destruct (decodeW Dg T) as [[[P0 T0|P0 T0|P0|P0] s0]|]; try discriminate.
  destruct T0; try discriminate. destruct R' as [|[[] G0] R0]; try discriminate.
  destruct (tail_eqb T t1 && _)%bool eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [ET ED]. apply tail_eqb_eq in ET. apply list_nat_eqb_eq in ED. subst T.
  intro H. injection H as <- <- <- <- <- <- <-.
  rewrite sdenL_nil. cbn [sden]. rewrite D, ED, phiW_O. cbn [app den]. rewrite den_app. reflexivity.
Qed.
Definition outCfg (P : nat) (L : list run) (s n G : N) (R : list run) (Z : list titem) : lscfg :=
  ((lm_out L n (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO (S P) t1) s))) t1 ((S0, G) :: R), Z), []).
Lemma outCfg_den P L s n G R Z :
  sdenL (outCfg P L s n G R Z) =
  cfgR (den L 0inf) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> den R (den (matI Z) 0inf)).
Proof.
  unfold outCfg. rewrite sdenL_nil. cbn [sden]. rewrite lm_out_app, lm_out_den, phiW_O. cbn [app den].
  rewrite den_app. reflexivity.
Qed.
End lin3s17_cross.

Module lin3e12_cls3.
Import Individual62 ES_v3 lin3r_rules lin3t_round lin3k_phi lin3r2_halt lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_tab lin3r15_cont lin3r16_win
 lin3e12_cls List Arith Lia NArith ZArith Bool ListNotations.
Definition cz3 : cls := mkC 8%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kc S0 3%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 85; PW8 68; PK8; PW8 23; PS8; PW8 98; PW8 13; PK8; PW8 23; PS8; PW8 69; PW8 32; PW8 13; PK8; PW8 23; PS8; PW8 69; PW8 10; PK8; PW8 23; PS8; PW8 16; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 13%N; Kv S0 1%nat 4%N 16%N]) 588%N 0%nat.
Lemma cz3_ok : tabOK [cz3] = true. Proof. vm_compute. reflexivity. Qed.
Definition pz3 : rpd :=
  RP [2%nat] [0; 0; 1; 0; 1; 0; 1; 0]%nat t1 [lin3r8_sym.Kc S0 3; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 25 10
     [0; 0; 1; 0; 1; 0; 1; 0; 0; 0]%nat t1 [] [Kv S0 1 4 16].
Lemma cz3_rp : rpOf cz3 = Some pz3.
Proof. vm_compute. reflexivity. Qed.
Lemma cz3_bnd : cB cz3 = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cz3_law : RowLaw cz3 pz3.
Proof. exact (rowLaw [cz3] cz3 pz3 cz3_ok (or_introl eq_refl) cz3_rp). Qed.
Lemma cz3_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  exists t, (588 <= t)%nat /\
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [0; 0; 1; 0; 1; 0; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> t /
  cfgR l (N.to_nat (c + 15)) (enc ([2%nat] ++ U ++ [0; 0; 1; 0; 1; 0; 1; 0; 0; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 12)) *> rr) /\
  forall i ci, (i <= t)%nat ->
    cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [0; 0; 1; 0; 1; 0; 1; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->> i / ci ->
    ~ Dpat ci.
Proof.
  intros Hc Hx HU.
  set (e := mkEnv (fun v => match v with O => c | _ => x end) (fun _ => []) (fun _ => uToks U)).
  assert (Hw : wf8 (cB cz3) e).
  { rewrite cz3_bnd. split; [split; [|split]|].
    - cbn [bx]. repeat constructor; cbn; lia.
    - constructor.
    - cbn [bt ct cu app]. constructor; [|constructor]. cbn [eT e].
      eapply Forall_impl; [|exact (uToks_23' U HU)]. intros t [->| ->]; lia.
    - cbn [cu]. constructor; [|constructor]. exact (uToks_23' U HU). }
  destruct (cz3_law e l rr U Hw eq_refl HU) as (t & Ht & R & D).
  exists t.
  cbn [pz3 pTop pLd pTl pRI pA pDd pLd' pTl' pRc pRO semL8 fold_right semI8] in R, D.
  unfold xv in R, D. cbn [ex e] in R, D.
  replace (N.to_nat (x + 0 - 0)) with (N.to_nat x) in R, D by lia.
  replace (N.to_nat (c + 25 - 10)) with (N.to_nat (c + 15)) in R by lia.
  replace (N.to_nat (x + 4 - 16)) with (N.to_nat (x - 12)) in R by lia.
  split; [|split; [exact R|exact D]].
  assert (EK : N.to_nat (cK cz3) = 588%nat) by (vm_compute; reflexivity). rewrite EK in Ht. exact Ht.
Qed.
End lin3e12_cls3.

Module lin3e12_unit3.
Import lin3k_phi.
Local Open Scope N_scope.
Definition xdy (y : ps) : nat := match y with lin3k_phi.pA => 1%nat | _ => 0%nat end.
End lin3e12_unit3.

Module lin3e15_inst.
Import lin3k_phi lin3s7_blk lin3e9_unit lin3e12_cls lin3e12_unit2 lin3e12_cls3 lin3e12_unit3 lin3e15_psi lin3e15_ucls lin3e15_cross Znumtheory.
Local Open Scope N_scope.
Definition uc110 (b : ps) : ucl := mkU 1 [b] (outP b) 6 4.
Definition ucfz : ucl := mkU 3 [pB; pD; pDp] [pC; pB; pB; pDp] 102 100.
Definition ucz3 (y : ps) : ucl := mkU 3 [y; pD; pD; pD] [y; pD; pD; pD; pC] 15 12.
Definition allcls : list ucl := [uc110 pB; uc110 pD; ucfz; ucz3 lin3k_phi.pA; ucz3 pC].
Lemma allcls_uOK : forallb (fun c => uOK c && (ue c <=? 4096)) allcls = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Forall_snoc1 (U : list nat) (d : nat) : Forall (fun d => (d <= 1)%nat) U -> (d <= 1)%nat ->
  Forall (fun d => (d <= 1)%nat) (U ++ [d]).
Proof. intros H Hd. apply Forall_app. split; [exact H|]. constructor; [exact Hd|constructor]. Qed.
Lemma uc110_run b : b = pB \/ b = pD -> URun (uc110 b).
Proof.
  intros Hb l n x U rr Hn Hx HU. cbn [uc110 ub uvi uvo udc ue].
  assert (HU' : Forall (fun d => (d <= 1)%nat) (U ++ [xdig b])).
  { apply Forall_snoc1; [exact HU|]. destruct Hb as [->| ->]; cbn; lia. }
  pose proof (c110_run l n x (U ++ [xdig b]) rr Hn Hx HU') as R.
  replace ([2%nat] ++ U ++ dg [b] ++ [0%nat]) with ([2%nat] ++ (U ++ [xdig b]) ++ [1%nat; 0%nat])
    by (destruct Hb as [->| ->]; cbn [dg outP xdig app]; rewrite <- !app_assoc; reflexivity).
  replace ([2%nat] ++ U ++ dg (outP b) ++ [0%nat]) with ([2%nat] ++ (U ++ [xdig b]) ++ [0; 0; 0; 0]%nat)
    by (destruct Hb as [->| ->]; cbn [dg outP xdig app]; rewrite <- !app_assoc; reflexivity).
  exact R.
Qed.
Lemma ucfz_run : URun ucfz.
Proof.
  intros l n x U rr Hn Hx HU. cbn [ucfz ub uvi uvo udc ue].
  destruct (cfz_run l n x U rr Hn Hx HU) as (t & _ & R & _).
  apply multistep_evstep_iff. exists t. exact R.
Qed.
Lemma ucz3_run y : y = lin3k_phi.pA \/ y = pC -> URun (ucz3 y).
Proof.
  intros Hy l n x U rr Hn Hx HU. cbn [ucz3 ub uvi uvo udc ue].
  assert (HU' : Forall (fun d => (d <= 1)%nat) (U ++ [xdy y])).
  { apply Forall_snoc1; [exact HU|]. destruct Hy as [->| ->]; cbn; lia. }
  destruct (cz3_run l n x (U ++ [xdy y]) rr Hn Hx HU') as (t & _ & R & _).
  replace ([2%nat] ++ U ++ dg [y; pD; pD; pD] ++ [0%nat]) with ([2%nat] ++ (U ++ [xdy y]) ++ [0; 0; 1; 0; 1; 0; 1; 0]%nat)
    by (destruct Hy as [->| ->]; cbn [dg xdy app]; rewrite <- !app_assoc; reflexivity).
  replace ([2%nat] ++ U ++ dg [y; pD; pD; pD; pC] ++ [0%nat])
    with ([2%nat] ++ (U ++ [xdy y]) ++ [0; 0; 1; 0; 1; 0; 1; 0; 0; 0]%nat)
    by (destruct Hy as [->| ->]; cbn [dg xdy app]; rewrite <- !app_assoc; reflexivity).
  apply multistep_evstep_iff. exists t. exact R.
Qed.
Theorem allcls_ok : clsOK allcls.
Proof.
  intros c Hin. pose proof allcls_uOK as HB. rewrite forallb_forall in HB. specialize (HB c Hin).
  apply andb_prop in HB as [H1 H2]. apply N.leb_le in H2. split; [exact H1|]. split; [exact H2|].
  cbn [allcls In] in Hin. destruct Hin as [<-|[<-|[<-|[<-|[<-|[]]]]]].
  - apply uc110_run. left. reflexivity.
  - apply uc110_run. right. reflexivity.
  - exact ucfz_run.
  - apply ucz3_run. left. reflexivity.
  - apply ucz3_run. right. reflexivity.
Qed.
Lemma bridge c P r u vN : r mod 4 = ub c -> RloG c P <= r -> (0 <= Y1 P r + uD c)%Z ->
  (Y1 P r + uD c < 2 * 4 ^ Z.of_nat (S P))%Z -> ((Y1 P r + uD c) mod 4 = 0)%Z ->
  lowW (Z.to_N (Y1 P r + uD c)) P = u ++ vN -> length vN = length (uvi c) -> Tv vN = Tv (uvi c) ->
  okG (u ++ uvi c) -> okG (u ++ uvo c) -> LandG c P r.
Proof.
  intros Hm Hlo H0 H2 H4 Ew Hl HT Hk1 Hk2.
  set (Yn := Z.to_N (Y1 P r + uD c)) in *.
  assert (EYn : Z.of_N Yn = (Y1 P r + uD c)%Z) by (unfold Yn; apply Z2N.id; exact H0).
  exists u, (4 ^ N.of_nat (S P) <=? Yn).
  apply (land_low c P r Yn u vN); try assumption.
  - apply N2Z.inj. rewrite N2Z.inj_mod, EYn. exact H4.
  - assert (E : Z.of_N (2 * 4 ^ N.of_nat (S P)) = (2 * 4 ^ Z.of_nat (S P))%Z)
      by (rewrite N2Z.inj_mul, N2Z.inj_pow, nat_N_Z; reflexivity).
    lia.
Qed.
Theorem LandP2_G P r : LandP2 P r -> LandG ucfz P r.
Proof.
  intros (Hm & Hlo & H0 & H2 & H4 & u & Ew & Hk1 & Hk2).
  assert (ED : uD ucfz = 4%Z) by reflexivity.
  apply (bridge ucfz P r u [pB; pD; pD]); rewrite ?ED; try assumption; try reflexivity.
  - unfold RloG, RloN2 in *. cbn [ucfz ub]. lia.
  - replace (Y1 P r + 4)%Z with (Y1 P r + 1 * 4)%Z by lia. rewrite Z.mod_add by lia. exact H4.
  - exact (okW_okG _ Hk1).
  - exact (okW_okG _ Hk2).
Qed.
End lin3e15_inst.

Module lin3s17_fast.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3s7_blk lin3e9_unit lin3e9_inv lin3e15_psi lin3e15_ucls lin3e15_cross
 lin3e15_inst lin3s14_ltape lin3s17_cross.
Local Open Scope N_scope.
Lemma some2 {A B : Type} (a a' : A) (b b' : B) : Some (a, b) = Some (a', b') -> a = a' /\ b = b'.
Proof. intro H. injection H as -> ->. split; reflexivity. Qed.
Definition idxF (E : Z) (cu cv : N) (len : nat) : N := Z.to_N (E + Z.of_N (cu + cv) + 2 * Z.of_nat len) / 3.
Lemma idxF_ok w E cu cv : okG w -> Ev w = E -> cellsW w = cu + cv -> idx w = idxF E cu cv (length w).
Proof.
  intros Hok HE Hc. destruct (okG_blk w Hok) as (Hf & _).
  pose proof (idx3 w Hf) as H3. rewrite HE, Hc in H3. unfold idxF. rewrite <- H3.
  replace (Z.to_N (3 * Z.of_N (idx w))) with (idx w * 3) by lia.
  rewrite N.div_mul by lia. reflexivity.
Qed.
Definition YhOf (A : Z) (P : nat) (r : N) (hb : bool) : Z :=
  (A - 4 * Z.of_N (r / 4) - (if hb then 4 ^ Z.of_nat (S P) else 0))%Z.
Definition exSf (c : ucl) (P : nat) (Yh : Z) (cu : N) (hb : bool) : N :=
  stOf (S P) hb (idxF (4 * Yh + uAl c) cu (cellsW (uvo c)) (S P)).
Definition exNf (c : ucl) (P : nat) (Yh : Z) (cu : N) (hb : bool) : N :=
  3 * (scN P - stOf P hb (idxF Yh cu (cellsW (uvi c)) P)) + 2 + udc c.
Lemma exit_fast c P r u hb : uOK c = true -> LandW c P r u hb ->
  exSG c P u hb = exSf c P (YhOf (AP P) P r hb) (cellsW u) hb /\
  exNG c P u hb = exNf c P (YhOf (AP P) P r hb) (cellsW u) hb.
Proof.
  intros Hok (Hm4 & Hlo & Hnu & Hlen & Hk1 & Hk2 & HY).
  unfold uOK in Hok.
  apply andb_prop in Hok as [Hk0 _]. apply andb_prop in Hk0 as [Hk0 _]. apply andb_prop in Hk0 as [Hk0 _].
  apply andb_prop in Hk0 as [Hk0 _]. apply andb_prop in Hk0 as [_ Hl2]. apply Nat.eqb_eq in Hl2.
  assert (EY : Ev (u ++ uvi c) = YhOf (AP P) P r hb).
  { unfold YhOf. unfold Y1 in HY. destruct hb; lia. }
  assert (Elo : length (u ++ uvo c) = S P) by (rewrite length_app in *; lia).
  assert (EV : Ev (u ++ uvo c) = (4 * YhOf (AP P) P r hb + uAl c)%Z).
  { rewrite <- EY. rewrite !(Ev_app u _ Hnu). unfold uAl. rewrite Hl2, Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
  unfold exSG, exNG, slG, exSf, exNf.
  rewrite (idxF_ok (u ++ uvo c) _ (cellsW u) (cellsW (uvo c)) Hk2 EV (cellsW_app' _ _)), Elo.
  rewrite (idxF_ok (u ++ uvi c) _ (cellsW u) (cellsW (uvi c)) Hk1 EY (cellsW_app' _ _)), Hlen.
  split; reflexivity.
Qed.
Definition kapF (P : nat) : N := cellsW (lin3e1b_fastphi2.blkW2 P (LpN P - 3)).
Lemma kapF_eq P : kapF P = kap P.
Proof. unfold kapF, kap. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_eq. reflexivity. Qed.
Definition APf (P : nat) : Z := (6 * Z.of_N (LpN P) - 8 - 2 * Z.of_nat P - Z.of_N (kapF P))%Z.
Lemma APf_eq P : (1 <= P)%nat -> APf P = AP P.
Proof. intro HP. unfold APf. rewrite kapF_eq, (AP_closed P HP). reflexivity. Qed.
Definition KUf (P : nat) : Z := (24 * Z.of_N (LpN P) - 6 * Z.of_nat P + 2 - 3 * Z.of_N (kapF P))%Z.
Lemma KUf_eq P : (1 <= P)%nat -> KUf P = KR P.
Proof. intro HP. unfold KUf. rewrite kapF_eq. exact (proj2 (KUc_ok P HP)). Qed.
Definition bOfF (q : nat) (s : N) : N :=
  lin3s10_core.usedFNC (FO q t1) s s + N.of_nat (lin3c1_cfdesc.usedEndF4 q t1) + N.of_nat (cQ q).
Lemma bOfF_eq q s : bOfF q s = bOf q s.
Proof. unfold bOfF, bOf. rewrite lin3s10_core.usedFNC_eq, lin3c1_cfdesc.usedEndF4_eq. reflexivity. Qed.
Definition hasMarker (R : list run) : bool :=
  match R with (S1, m) :: (S0, G2) :: _ => (m =? 6) && (4096 <=? G2) | _ => false end.
End lin3s17_fast.

Module lin3c7_cross.
Import lin3r_rules lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3s7_blk lin3e15_ucls lin3e15_cross lin3e15_inst lin3s14_ltape lin3s17_cross
 lin3s17_fast.
Local Open Scope N_scope.
Fixpoint lowN (l : list N) (h : nat) : list ps := match h with O => [] | S h' => pairOf (nth h' l 0) :: lowN l h' end.
Fixpoint lowL (l : list N) (h : nat) (acc : list ps) {struct h} : list ps :=
  match h with
  | O => acc
  | S h' => match l with [] => lowL [] h' (pD :: acc) | d :: l' => lowL l' h' (pairOf d :: acc) end
  end.
Definition lowWL (T : N) (h : nat) : list ps := lowL (tl (lin3e0_fastphi.digN T)) h [].
Lemma lowN_nil h : lowN [] h = repeat pD h.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [lowN repeat]. rewrite IH. destruct h; reflexivity. Qed.
Lemma repeat_snoc {A} (a : A) h : repeat a h ++ [a] = a :: repeat a h.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [repeat app]. rewrite IH. reflexivity. Qed.
Lemma lowN_cons d l h : lowN (d :: l) (S h) = lowN l h ++ [pairOf d].
Proof. induction h as [|h IH]; [reflexivity|]. change (lowN (d :: l) (S (S h))) with (pairOf (nth h l 0) :: lowN (d :: l) (S h)). rewrite IH. reflexivity. Qed.
Lemma lowL_spec h : forall l acc, lowL l h acc = lowN l h ++ acc.
Proof.
  induction h as [|h IH]; intros l acc; [reflexivity|]. destruct l as [|d l]; cbn [lowL].
  - rewrite IH, !lowN_nil. change (repeat pD (S h)) with (pD :: repeat pD h). rewrite <- repeat_snoc, <- app_assoc. reflexivity.
  - rewrite IH, lowN_cons, <- app_assoc. reflexivity.
Qed.
Lemma lowW_lowN T h : lowW T h = lowN (tl (lin3e0_fastphi.digN T)) h.
Proof.
  destruct (lin3e0_fastphi.digN_spec T) as [Hv HF].
  induction h as [|h IH]; [reflexivity|]. cbn [lowW lowN]. rewrite IH. f_equal. f_equal.
  rewrite <- Hv at 1. rewrite lin3s11_train.val4_digit by exact HF.
  destruct (lin3e0_fastphi.digN T); destruct h; reflexivity.
Qed.
Lemma lowWL_eq T h : lowWL T h = lowW T h.
Proof. unfold lowWL. rewrite lowL_spec, app_nil_r, lowW_lowN. reflexivity. Qed.
End lin3c7_cross.

Module lin3z09_blkw.
(* the words of the tape register over lin3z09_word (two passes per word, no copy of 3 rho + 1 and none of LpN P), each proven equal to the
   model's: blkY = blkN, cellY = its cells, dgE P s z = digits of the even family, phiOY = digits of the odd family, cellO = their cells. *)
Import Lia Individual62 lin3k_phi lin3b1_jump lin3s7_blk lin3s7_cells lin3z04_blk lin3z09_word List Arith NArith Bool ListNotations.
Local Open Scope N_scope.
Lemma lft_rng n t : 4 ^ N.of_nat n * lft n t <= t /\ t < 4 ^ N.of_nat n * (lft n t + 1).
Proof.
  pose proof (mk_val capC n t 1 0 []) as H. destruct (mk_ok capC n t 1 0 []) as (O1 & O2 & _); [exact I|cbn; lia|reflexivity|].
  pose proof (val_lt capC _ O1) as HL. rewrite O2 in HL. cbn [length val] in H, HL. rewrite Nat.add_0_r in H, HL. change (4 ^ N.of_nat 0) with 1 in H.
  rewrite N.mul_add_distr_l. lia.
Qed.
(* the word of rho < LpN P *)
Lemma rd_E P rho r : rd P (ofn P) rho c1 = Some r -> luR r = Some c0 -> wdR r = blkN P rho /\ ceR r = cellsW (blkN P rho) /\ rho < LpN P.
Proof.
  intros H U. rewrite ofn_eq in H. destruct (rd_ok _ _ _ _ H) as (_ & L & W). rewrite U in L. cbn [lfOK crN] in L.
  cbn [crN] in W, L. destruct (W rho) as [W1 W2]; [rewrite L; lia|]. split; [exact W1|]. split; [exact W2|].
  pose proof (lft_rng (S P) (3 * rho + crN c1)) as R. cbn [crN] in R, W, L. rewrite L, pow_L in R. lia.
Qed.
(* the word of the odd family above the middle: s = LpN P + 1 + rho *)
Lemma rd_O P s r : 0 < s -> rd P (ofn P) (N.pred s) c2 = Some r -> luR r = Some c1 ->
  wdR r = blkN P (s - LpN P - 1) /\ ceR r = cellsW (blkN P (s - LpN P - 1)) /\ LpN P < s.
Proof.
  intros Hs H U. rewrite ofn_eq in H. destruct (rd_ok _ _ _ _ H) as (_ & L & W). rewrite U in L. cbn [lfOK crN] in L.
  pose proof (lft_rng (S P) (3 * N.pred s + crN c2)) as R. cbn [crN] in R, W, L. rewrite L, pow_L in R.
  destruct (W (s - LpN P - 1)) as [W1 W2]; [rewrite L, pow_L; lia|]. split; [exact W1|]. split; [exact W2|lia].
Qed.
Definition blkY (P : nat) (rho : N) : list ps :=
  match rd P (ofn P) rho c1 with Some r => match luR r with Some c0 => wdR r | _ => blkX P rho end | None => blkX P rho end.
Definition cellY (P : nat) (rho : N) : N :=
  match rd P (ofn P) rho c1 with Some r => match luR r with Some c0 => ceR r | _ => cellsW (blkX P rho) end | None => cellsW (blkX P rho) end.
Definition dgE (P : nat) (rho : N) (z : list nat) : list nat :=
  match rd P (ofn P) rho c1 with Some r => match luR r with Some c0 => dgR r z | _ => dg (blkX P rho) ++ z end | None => dg (blkX P rho) ++ z end.
Theorem blkY_eq P rho : blkY P rho = blkN P rho.
Proof.
  unfold blkY. destruct (rd P (ofn P) rho c1) as [r|] eqn:E; [|apply blkX_N]. destruct (luR r) as [[]|] eqn:U; try apply blkX_N. apply (rd_E _ _ _ E U).
Qed.
Theorem cellY_eq P rho : cellY P rho = cellsW (blkN P rho).
Proof.
  unfold cellY. destruct (rd P (ofn P) rho c1) as [r|] eqn:E; [|rewrite blkX_N; reflexivity].
  destruct (luR r) as [[]|] eqn:U; try (rewrite blkX_N; reflexivity). apply (rd_E _ _ _ E U).
Qed.
Theorem dgE_eq P rho z : dgE P rho z = dg (blkN P rho) ++ z.
Proof.
  unfold dgE. destruct (rd P (ofn P) rho c1) as [r|] eqn:E; [|rewrite blkX_N; reflexivity].
  destruct (luR r) as [[]|] eqn:U; try (rewrite blkX_N; reflexivity). rewrite dgR_ok. destruct (rd_E _ _ _ E U) as [-> _]. reflexivity.
Qed.
Theorem blkY_W2 P rho : blkY P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof. rewrite blkY_eq, lin3e1b_fastphi2.blkW2_eq. symmetry. apply lin3e0_fastphi.blkW_eq. Qed.
(* the odd family: phiON of lin3b1_jump *)
Definition phiO0 (P : nat) (s : N) : list nat :=
  if s =? 0 then (2 :: 2 :: dg (blkN P (LpN P - 1)) ++ [0])%nat
  else if s <=? LpN P then (2 :: 1 :: dg (blkN P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkN P (s - LpN P - 1)) ++ [0])%nat.
Definition phiOs (P : nat) (s : N) : list nat :=
  if s =? 0 then (2 :: 2 :: dgE P (lin3e0_fastphi.LpF P - 1) [0])%nat
  else if s <=? lin3e0_fastphi.LpF P then (2 :: 1 :: dgE P (s - 1) [0])%nat
  else (2 :: 0 :: dgE P (s - lin3e0_fastphi.LpF P - 1) [0])%nat.
Lemma phiOs_eq P s : phiOs P s = phiO0 P s.
Proof. unfold phiOs, phiO0. rewrite !dgE_eq, !lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Definition phiOY (P : nat) (s : N) : list nat :=
  if s =? 0 then phiOs P s else
  let NP := ofn P in let q := N.pred s in
  match rd P NP q c1 with
  | Some r =>
    match luR r with
    | Some c0 => (2 :: 1 :: dgR r [0])%nat
    | Some c1 => match rd P NP q c2 with
                 | Some r2 => match luR r2 with Some c1 => (2 :: 0 :: dgR r2 [0])%nat | _ => phiOs P s end
                 | None => phiOs P s
                 end
    | _ => phiOs P s
    end
  | None => phiOs P s
  end.
Theorem phiOY_ok P s : phiOY P s = phiO0 P s.
Proof.
  unfold phiOY. cbv zeta. destruct (N.eqb_spec s 0) as [|Hs]; [apply phiOs_eq|].
  destruct (rd P (ofn P) (N.pred s) c1) as [r|] eqn:E; [|apply phiOs_eq].
  destruct (luR r) as [[]|] eqn:U; try apply phiOs_eq.
  - destruct (rd_E _ _ _ E U) as (W & _ & R). rewrite dgR_ok, W. unfold phiO0. destruct (N.eqb_spec s 0); [lia|]. destruct (N.leb_spec s (LpN P)); [|lia].
    replace (N.pred s) with (s - 1) by lia. reflexivity.
  - destruct (rd P (ofn P) (N.pred s) c2) as [r2|] eqn:E2; [|apply phiOs_eq]. destruct (luR r2) as [[]|] eqn:U2; try apply phiOs_eq.
    destruct (rd_O P s r2 ltac:(lia) E2 U2) as (W & _ & R). rewrite dgR_ok, W. unfold phiO0. destruct (N.eqb_spec s 0); [lia|]. destruct (N.leb_spec s (LpN P)); [lia|]. reflexivity.
Qed.
Definition cellOs (P : nat) (s : N) : N :=
  if s =? 0 then 13 + 6 * N.of_nat P + cellY P (lin3e0_fastphi.LpF P - 1)
  else let L := lin3e0_fastphi.LpF P in
    if s <=? L then 12 + 6 * N.of_nat P + cellY P (s - 1) else 11 + 6 * N.of_nat P + cellY P (s - L - 1).
Definition cellO (P : nat) (s : N) : N :=
  if s =? 0 then cellOs P s else
  let NP := ofn P in let q := N.pred s in
  match rd P NP q c1 with
  | Some r =>
    match luR r with
    | Some c0 => 12 + 6 * NP + ceR r
    | Some c1 => match rd P NP q c2 with
                 | Some r2 => match luR r2 with Some c1 => 11 + 6 * NP + ceR r2 | _ => cellOs P s end
                 | None => cellOs P s
                 end
    | _ => cellOs P s
    end
  | None => cellOs P s
  end.
Theorem cellO_ok P s : cellO P s = cellOs P s.
Proof.
  unfold cellO. cbv zeta. destruct (N.eqb_spec s 0) as [|Hs]; [reflexivity|].
  destruct (rd P (ofn P) (N.pred s) c1) as [r|] eqn:E; [|reflexivity]. destruct (luR r) as [[]|] eqn:U; try reflexivity.
  - destruct (rd_E _ _ _ E U) as (_ & W & R). rewrite W, ofn_eq. unfold cellOs. destruct (N.eqb_spec s 0); [lia|]. cbv zeta. rewrite lin3e0_fastphi.LpF_eq.
    destruct (N.leb_spec s (LpN P)); [|lia]. rewrite cellY_eq. replace (N.pred s) with (s - 1) by lia. reflexivity.
  - destruct (rd P (ofn P) (N.pred s) c2) as [r2|] eqn:E2; [|reflexivity]. destruct (luR r2) as [[]|] eqn:U2; try reflexivity.
    destruct (rd_O P s r2 ltac:(lia) E2 U2) as (_ & W & R). rewrite W, ofn_eq. unfold cellOs. destruct (N.eqb_spec s 0); [lia|]. cbv zeta. rewrite lin3e0_fastphi.LpF_eq.
    destruct (N.leb_spec s (LpN P)); [lia|]. rewrite cellY_eq. reflexivity.
Qed.
End lin3z09_blkw.

Module lin3z09_reg.
(* reading and writing the tape register in linear time with small constants.
   Every function is proven equal to the one it replaces:
     regR Dg T    = rle_cells (S0 :: flat (enc Dg) ++ tc T)      digits to runs without the cells
     parseRY RR   = lin3s11_frame.parse7R RR                     small quotients by table
     decodeY Dg T = lin3e0_sim7.decodeW Dg T                     one pass: the digits of the quotient by 3 as they come
     memY P Dg    = lin3s9_uo.memOKQ P Dg                        four letters are looked at before the fresh word is built
     wtryY        = lin3r4_win.wtry                              the next split is tried only when this one fails (wtry tries all 24)
     bey          = lin3s12_aend.BEc                             constructors *)
(* ---------- writing ---------- *)
Import Lia Individual62 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_dec lin3b2_fast lin3e0_sim7 lin3s4_sim
 lin3s11_frame lin3s9_fresh lin3s9_uo lin3z09_word List Arith NArith ZArith Bool ListNotations.
Fixpoint goD (Dg : list nat) (R : list run) : list run :=
  match Dg with
  | [] => R
  | d :: D1 => let r := goD D1 R in
    let r1 := match r with (S1, k) :: r' => (S1, (k + 3)%N) :: r' | _ => (S1, 3%N) :: r end in
    match d with O => r1 | _ => (S0, N.of_nat d) :: r1 end
  end.
Definition regR (Dg : list nat) (T : tailT) : list run := pushc S0 (goD Dg (rle_cells (tc T))).
Lemma cells_dt d cs : flat (dt d) ++ cs = repeat S0 d ++ S1 :: S1 :: S1 :: cs.
Proof.
  destruct d as [|k]; [reflexivity|]. cbn [dt]. unfold flat. rewrite flat_map_app. change (S k) with (1 + k)%nat. rewrite <- !app_assoc.
  induction k as [|k IH]; [reflexivity|]. cbn [repeat flat_map rc app]. cbn [repeat flat_map rc app] in IH. rewrite IH. reflexivity.
Qed.
Lemma push111 R : pushc S1 (pushc S1 (pushc S1 R)) = match R with (S1, k) :: r' => (S1, (k + 3)%N) :: r' | _ => (S1, 3%N) :: R end.
Proof. destruct R as [|[[] k] r]; [reflexivity|reflexivity|]. cbn [pushc sym_eqb]. do 2 f_equal; try lia. Qed.
Lemma rle0 d k r : forall cs, rle_cells cs = (S1, k) :: r ->
  rle_cells (repeat S0 d ++ cs) = match d with O => (S1, k) :: r | _ => (S0, N.of_nat d) :: (S1, k) :: r end.
Proof.
  intros cs E. induction d as [|d IH]; [exact E|]. cbn [repeat app rle_cells]. rewrite IH. destruct d as [|d]; [reflexivity|].
  cbn [pushc sym_eqb]. do 2 f_equal; try lia.
Qed.
Lemma goD_eq cs : forall Dg, goD Dg (rle_cells cs) = rle_cells (flat (enc Dg) ++ cs).
Proof.
  induction Dg as [|d D1 IH]; [reflexivity|]. cbn [goD enc]. unfold flat. rewrite flat_map_app. fold (flat (dt d)). fold (flat (enc D1)).
  rewrite <- app_assoc, cells_dt, IH. cbv zeta.
  set (R := rle_cells (flat (enc D1) ++ cs)).
  assert (E : rle_cells (S1 :: S1 :: S1 :: flat (enc D1) ++ cs) = match R with (S1, k) :: r' => (S1, (k + 3)%N) :: r' | _ => (S1, 3%N) :: R end)
    by (cbn [rle_cells]; fold R; apply push111).
  destruct R as [|[[] k] r]; rewrite (rle0 d _ _ _ E); destruct d; reflexivity.
Qed.
Theorem regR_eq Dg T : regR Dg T = rle_cells (S0 :: flat (enc Dg) ++ tc T).
Proof. unfold regR. rewrite goD_eq. reflexivity. Qed.
Definition outY (L0 : list run) (n : N) (Dg : list nat) (T : tailT) (R2 : list run) : rcfg :=
  (C, (S0, 2%N) :: (S1, n) :: L0, S1, regR Dg T ++ R2).
Lemma outY_eq L0 n Dg T R2 : outY L0 n Dg T R2 = lm_out L0 n (enc Dg) T R2.
Proof. unfold outY, lm_out. rewrite regR_eq. reflexivity. Qed.

(* the same from the letters of the word (rt) *)
Fixpoint goT (X : list rt) (R : list run) : list run :=
  match X with
  | [] => R
  | x :: X1 => let r := goT X1 R in
    match x with
    | Tp => pushc S0 r
    | T0 => match r with (S1, k) :: r' => (S1, (k + 3)%N) :: r' | _ => (S1, 3%N) :: r end
    | T1 => (S0, 1%N) :: match r with (S1, k) :: r' => (S1, (k + 3)%N) :: r' | _ => (S1, 3%N) :: r end
    end
  end.
Lemma goT_eq cs : forall X, goT X (rle_cells cs) = rle_cells (flat X ++ cs).
Proof.
  induction X as [|x X IH]; [reflexivity|]. cbn [goT]. rewrite IH. unfold flat. cbn [flat_map]. fold (flat X). rewrite <- app_assoc.
  destruct x; cbn [rc app rle_cells]; [reflexivity| |]; rewrite push111; [reflexivity|].
  destruct (rle_cells (flat X ++ cs)) as [|[[] k] r]; reflexivity.
Qed.
Definition outT (L0 : list run) (n : N) (X : list rt) (T : tailT) (R2 : list run) : rcfg :=
  (C, (S0, 2%N) :: (S1, n) :: L0, S1, pushc S0 (goT X (rle_cells (tc T))) ++ R2).
Lemma outT_eq L0 n X T R2 : outT L0 n X T R2 = lm_out L0 n X T R2.
Proof. unfold outT, lm_out. rewrite goT_eq. reflexivity. Qed.

(* ---------- reading ---------- *)
Definition dm3 (j : N) : N * N :=
  match j with
  | 3%N => (1%N, 0%N) | 6%N => (2%N, 0%N) | 4%N => (1%N, 1%N) | 9%N => (3%N, 0%N) | 5%N => (1%N, 2%N)
  | _ => ((j / 3)%N, (j mod 3)%N)
  end.
Lemma dm3_eq j : dm3 j = ((j / 3)%N, (j mod 3)%N).
Proof. unfold dm3. repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity. Qed.
Fixpoint goY (RR : list run) (acc : list nat) {struct RR} : option (list nat * tailT * list run) :=
  match RR with
  | (S0, a) :: R1 =>
    match R1 with
    | (S1, j) :: R2 =>
      if (a <=? dmax)%N then
        let '(q, rm) := dm3 j in
        if (q =? 0)%N then
          if (j =? 2)%N then
            (if (a =? 1)%N then Some (rev_append acc [], t011, R2)
             else if (a =? 2)%N then Some (rev_append acc [], t0011, R2) else None)
          else None
        else if (q <=? qmax)%N then
          let acc' := match q with 1%N => N.to_nat a :: acc | _ => repeat 0%nat (N.to_nat q - 1)%nat ++ N.to_nat a :: acc end in
          if (rm =? 0)%N then goY R2 acc'
          else if (rm =? 1)%N then Some (rev_append acc' [], t1, R2) else Some (rev_append acc' [], t11, R2)
        else None
      else Some (rev_append acc [], tE, RR)
    | _ => Some (rev_append acc [], tE, RR)
    end
  | _ => Some (rev_append acc [], tE, RR)
  end.
Lemma goY_eq : forall RR acc, goY RR acc = parse_go7 RR acc.
Proof.
  fix IH 1. intros [|[[] a] R1] acc; [reflexivity| |reflexivity]. destruct R1 as [|[[] j] R2]; [reflexivity|reflexivity|].
  cbn [goY parse_go7]. destruct (a <=? dmax)%N; [|reflexivity]. rewrite dm3_eq. cbv zeta.
  destruct (j / 3 =? 0)%N; [reflexivity|]. destruct (j / 3 <=? qmax)%N; [|reflexivity].
  replace (match (j / 3)%N with 1%N => N.to_nat a :: acc | _ => repeat 0%nat (N.to_nat (j / 3) - 1)%nat ++ N.to_nat a :: acc end)
    with (repeat 0%nat (N.to_nat (j / 3) - 1)%nat ++ N.to_nat a :: acc) by (destruct (j / 3)%N as [|[p|p|]]; reflexivity).
  rewrite IH. reflexivity.
Qed.
Definition parseRY (RR : list run) : option (list nat * tailT * list run) :=
  match RR with
  | (S0, a) :: R1 => if (1 <=? a)%N then goY ((S0, a - 1)%N :: R1) [] else None
  | _ => None
  end.
Lemma parseRY_eq RR : parseRY RR = parse7R RR.
Proof. destruct RR as [|[[] a] R1]; try reflexivity. unfold parseRY, parse7R. rewrite goY_eq. reflexivity. Qed.
Definition parseY (RR : list run) : option (list nat * tailT) := match parseRY RR with Some (Dg, T, _) => Some (Dg, T) | None => None end.
Lemma parseY_eq RR : parseY RR = parse7 RR.
Proof. unfold parseY. rewrite parseRY_eq, parse7_R. reflexivity. Qed.

(* ---------- division by 3 and the value of a word ---------- *)
Local Open Scope N_scope.
Definition db0 (q : N) : N := match q with N0 => N0 | Npos p => Npos (xO p) end.
Definition db1 (q : N) : N := match q with N0 => 1 | Npos p => Npos (xI p) end.
Fixpoint d3 (p : positive) : N * N :=
  match p with
  | xH => (0, 1)
  | xO p' => let '(q, r) := d3 p' in match r with N0 => (db0 q, 0) | Npos xH => (db0 q, 2) | _ => (db1 q, 1) end
  | xI p' => let '(q, r) := d3 p' in match r with N0 => (db0 q, 1) | Npos xH => (db1 q, 0) | _ => (db1 q, 2) end
  end.
Lemma db0_ok q : db0 q = 2 * q. Proof. destruct q; reflexivity. Qed.
Lemma db1_ok q : db1 q = 2 * q + 1. Proof. destruct q; reflexivity. Qed.
Lemma d3_ok p : let '(q, r) := d3 p in Npos p = 3 * q + r /\ (r = 0 \/ r = 1 \/ r = 2).
Proof.
  induction p as [p IH|p IH|]; [| |cbn; lia]; cbn [d3]; destruct (d3 p) as [q r]; destruct IH as [E [-> |[-> | ->]]]; rewrite ?db0_ok, ?db1_ok; lia.
Qed.
Definition dv3 (n : N) : N := match n with N0 => 0 | Npos p => fst (d3 p) end.
Lemma dv3_eq n : dv3 n = n / 3.
Proof.
  destruct n as [|p]; [reflexivity|]. pose proof (d3_ok p) as H. unfold dv3. destruct (d3 p) as [q r]. destruct H as [E Hr]. cbn [fst].
  apply (N.div_unique _ _ q r); lia.
Qed.
Definition dc0 (v : N) : N := match v with N0 => 0 | Npos p => Npos (xO (xO p)) end.
Definition dc1 (v : N) : N := match v with N0 => 1 | Npos p => Npos (xI (xO p)) end.
Definition dc2 (v : N) : N := match v with N0 => 2 | Npos p => Npos (xO (xI p)) end.
Definition dc3 (v : N) : N := match v with N0 => 3 | Npos p => Npos (xI (xI p)) end.
Lemma dc_ok v : dc0 v = 4 * v /\ dc1 v = 1 + 4 * v /\ dc2 v = 2 + 4 * v /\ dc3 v = 3 + 4 * v.
Proof. destruct v; cbn [dc0 dc1 dc2 dc3]; lia. Qed.
Fixpoint rp0 (n : nat) (v : N) : N := match n with O => v | S n' => rp0 n' (dc0 v) end.
Lemma rep_mid n (acc : list N) : 0 :: repeat 0 n ++ acc = repeat 0 n ++ 0 :: acc.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat app]. rewrite <- IH. reflexivity. Qed.
Lemma rp0_ok n : forall acc, ofdig4 (repeat 0 n ++ acc) = rp0 n (ofdig4 acc).
Proof.
  induction n as [|n IH]; intro acc; [reflexivity|]. cbn [repeat app rp0]. rewrite rep_mid, IH. cbn [ofdig4]. destruct (dc_ok (ofdig4 acc)) as [E _]. rewrite E. reflexivity.
Qed.
Fixpoint xvY (w : list ps) (v c : N) : N * N :=
  match w with
  | [] => (v, c + 1)
  | x :: w' =>
    match x with
    | pD => xvY w' (dc0 v) (c + 3) | pC => xvY w' (dc1 v) (c + 2) | pB => xvY w' (dc2 v) (c + 4) | lin3k_phi.pA => xvY w' (dc3 v) (c + 3)
    | pDp => (rp0 (length w') (dc0 v), c + 1) | pBp => (rp0 (length w') (dc2 v), c + 2)
    end
  end.
Lemma xvY_ok w : forall acc c, xvY w (ofdig4 acc) c = (ofdig4 (fst (xacc w acc c)), snd (xacc w acc c)).
Proof.
  induction w as [|x w IH]; intros acc c; [reflexivity|]. destruct (dc_ok (ofdig4 acc)) as (E0 & E1 & E2 & E3).
  destruct x; cbn [xvY xacc]; rewrite ?E0, ?E1, ?E2, ?E3; try (rewrite <- IH; reflexivity); cbn [fst snd]; rewrite rp0_ok; reflexivity.
Qed.
Definition rhoY (w : list ps) : N := let '(v, c) := xvY w 0 0 in dv3 (dc0 v + c - 1).
Lemma rhoY_eq w : rhoY w = rhoW w.
Proof.
  unfold rhoY, rhoW. change 0 with (ofdig4 []) at 1. rewrite xvY_ok. destruct (xacc w [] 0) as [ds c]. cbn [fst snd].
  destruct (dc_ok (ofdig4 ds)) as [E _]. rewrite dv3_eq, E. reflexivity.
Qed.
(* the word and its index in one pass: digits of the quotient by 3 as they come (remainder r), the number of B less the number of C (d) *)
Fixpoint evl {A} (l : list A) : bool := match l with [] => true | _ :: l1 => match l1 with [] => false | _ :: l2 => evl l2 end end.
Lemma evl_eq {A} : forall l : list A, evl l = Nat.even (length l).
Proof. fix IH 1. intros [|a [|b l]]; [reflexivity|reflexivity|]. cbn [evl length Nat.even]. apply IH. Qed.
Definition dcr (r : cr) (v : N) : N := match r with c0 => dc0 v | c1 => dc1 v | c2 => dc2 v end.
(* after a frozen letter the rest are zero digits of the value; the pairs are still read *)
Fixpoint pdF (l : list nat) (v : N) (r : cr) (n : nat) : option (N * nat) :=
  match l with
  | [] => None
  | a :: l1 => match l1 with
    | [] => match a with O => Some (v, n) | _ => None end
    | b :: l2 => match pair_of a b with Some _ => pdF l2 (dcr r v) r (S n) | None => None end
    end
  end.
Inductive pdr := PD (v : N) (r : cr) (d : sdf) (m : nat) (e : N) (n : nat).
Definition pdZ (l : list nat) (v : N) (r : cr) (d : sdf) (m : nat) (e : N) : option pdr :=
  match pdF l v r (S m) with Some (v', n) => Some (PD v' r d m e n) | None => None end.
Fixpoint pdN (l : list nat) (v : N) (r : cr) (d : sdf) (n : nat) {struct l} : option pdr :=
  match l with
  | [] => None
  | a :: l1 => match l1 with
    | [] => match a with O => Some (PD v r d n 0 n) | _ => None end
    | b :: l2 =>
      match a with
      | O => match b with
        | O => match r with c0 => pdN l2 (dc0 v) c1 (dec d) (S n) | c1 => pdN l2 (dc1 v) c2 (dec d) (S n) | c2 => pdN l2 (dc3 v) c0 (dec d) (S n) end
        | S O => match r with c0 => pdN l2 (dc0 v) c0 d (S n) | c1 => pdN l2 (dc1 v) c1 d (S n) | c2 => pdN l2 (dc2 v) c2 d (S n) end
        | S (S O) => pdZ l2 (dcr r v) r d n 0
        | _ => None
        end
      | S O => match b with
        | O => match r with c0 => pdN l2 (dc1 v) c0 d (S n) | c1 => pdN l2 (dc2 v) c1 d (S n) | c2 => pdN l2 (dc3 v) c2 d (S n) end
        | S O => match r with c0 => pdN l2 (dc0 v) c2 (inc d) (S n) | c1 => pdN l2 (dc2 v) c0 (inc d) (S n) | c2 => pdN l2 (dc3 v) c1 (inc d) (S n) end
        | S (S O) => match r with c0 => pdZ l2 (dc0 v) c2 d n 1 | c1 => pdZ l2 (dc2 v) c0 d n 1 | c2 => pdZ l2 (dc3 v) c1 d n 1 end
        | _ => None
        end
      | _ => None
      end
    end
  end.
Lemma snoc2 (a b : nat) l2 B z : a :: b :: l2 = B ++ [z] -> Nat.even (length B) = true -> exists B2, B = a :: b :: B2 /\ l2 = B2 ++ [z] /\ Nat.even (length B2) = true.
Proof.
  intros H E. destruct B as [|x [|y B2]]; [discriminate H|discriminate E|]. cbn [app] in H. injection H as <- <- ->. exists B2. repeat split. exact E.
Qed.
Lemma snoc1 (a : nat) B z : [a] = B ++ [z] -> B = [] /\ z = a.
Proof. destruct B as [|x [|y B]]; intro H; [injection H as ->; split; reflexivity|discriminate H|discriminate H]. Qed.
Lemma dcr_ok r v : dcr r v = crN r + 4 * v.
Proof. destruct (dc_ok v) as (E0 & E1 & E2 & _). destruct r; cbn [dcr crN]; lia. Qed.
Definition pdF_spec (B : list nat) (z : nat) (v : N) (r : cr) (n : nat) (o : option (N * nat)) : Prop :=
  match o with
  | None => z <> O \/ pairs B = None
  | Some (v', n') => z = O /\ exists w, pairs B = Some w /\ n' = (n + length w)%nat /\ 3 * v' + crN r = rp0 (length w) (3 * v + crN r)
  end.
Lemma pdF_ok : forall l B z v r n, l = B ++ [z] -> Nat.even (length B) = true -> pdF_spec B z v r n (pdF l v r n).
Proof.
  fix IH 1. intros [|a [|b l2]] B z v r n H E.
  - destruct B; discriminate H.
  - apply snoc1 in H. destruct H as [-> ->]. destruct a; [|left; discriminate]. split; [reflexivity|]. exists (@nil ps). cbn. repeat split. lia.
  - destruct (snoc2 _ _ _ _ _ H E) as (B2 & -> & Hl & E2). cbn [pdF]. pose proof (IH l2 B2 z (dcr r v) r (S n) Hl E2) as J.
    unfold pdF_spec in *. cbn [pairs]. destruct (pair_of a b) as [x|]; [|right; reflexivity].
    destruct (pdF l2 (dcr r v) r (S n)) as [[v' n']|].
    + destruct J as (Hz & w & P & N1 & V). split; [exact Hz|]. rewrite P. exists (x :: w). split; [reflexivity|]. cbn [length rp0]. split; [lia|].
      rewrite V. f_equal. rewrite dcr_ok. destruct (dc_ok (3 * v + crN r)) as [-> _]. lia.
    + destruct J as [J|J]; [left; exact J|right; rewrite J; reflexivity].
Qed.
Definition pd_spec (B : list nat) (z : nat) (v : N) (r : cr) (d : sdf) (n : nat) (o : option pdr) : Prop :=
  match o with
  | None => z <> O \/ pairs B = None
  | Some (PD v' r' d' m' e n') => z = O /\ exists w, pairs B = Some w /\ n' = (n + length w)%nat /\ ((0 <= Z.of_nat n + sdZ d)%Z -> (0 <= Z.of_nat m' + sdZ d')%Z) /\
    forall V C, V = 3 * v + crN r -> Z.of_N C = (3 * Z.of_nat n + sdZ d)%Z ->
      fst (xvY w V C) = 3 * v' + crN r' /\ Z.of_N (snd (xvY w V C)) = (3 * Z.of_nat m' + sdZ d' + Z.of_N e + 1)%Z
  end.
Lemma inc_ok d : sdZ (inc d) = (sdZ d + 1)%Z. Proof. destruct d as [m|[|m]]; cbn [sdZ]; lia. Qed.
Lemma dec_ok d : sdZ (dec d) = (sdZ d - 1)%Z. Proof. destruct d as [[|m]|m]; cbn [sdZ]; lia. Qed.
Lemma pdN_ok : forall l B z v r d n, l = B ++ [z] -> Nat.even (length B) = true -> pd_spec B z v r d n (pdN l v r d n).
Proof.
  fix IH 1. intros [|a [|b l2]] B z v r d n H E.
  - destruct B; discriminate H.
  - apply snoc1 in H. destruct H as [-> ->]. destruct a; [|left; discriminate]. split; [reflexivity|]. exists (@nil ps). split; [reflexivity|]. split; [cbn; lia|]. split; [intro Hp; exact Hp|].
    intros V C HV HC. cbn [xvY fst snd]. split; [exact HV|]. lia.
  - destruct (snoc2 _ _ _ _ _ H E) as (B2 & -> & Hl & E2). clear H E.
    assert (F : forall x v1 r1 d1 (g : N -> N) k, pair_of a b = Some x -> (forall w V C, xvY (x :: w) V C = xvY w (g V) (C + k)) ->
      (forall V, V = 3 * v + crN r -> g V = 3 * v1 + crN r1) -> (sdZ d1 + 3 = sdZ d + Z.of_N k)%Z -> 2 <= k ->
      pd_spec (a :: b :: B2) z v r d n (pdN l2 v1 r1 d1 (S n))).
    { intros x v1 r1 d1 g k Px X G D K2. pose proof (IH l2 B2 z v1 r1 d1 (S n) Hl E2) as J. unfold pd_spec in *. cbn [pairs]. rewrite Px.
      destruct (pdN l2 v1 r1 d1 (S n)) as [[v' r' d' m' e n']|].
      - destruct J as (Hz & w & P & N1 & W0 & W). split; [exact Hz|]. rewrite P. exists (x :: w). split; [reflexivity|]. split; [cbn [length]; lia|]. split; [lia|].
        intros V C HV HC. rewrite X. apply W; [exact (G V HV)|lia].
      - destruct J as [J|J]; [left; exact J|right; rewrite J; reflexivity]. }
    assert (K : forall x v1 r1 e (g : N -> N), pair_of a b = Some x -> (forall w V C, xvY (x :: w) V C = (rp0 (length w) (g V), C + 1 + e)) ->
      (forall V, V = 3 * v + crN r -> g V = 3 * v1 + crN r1) ->
      pd_spec (a :: b :: B2) z v r d n (pdZ l2 v1 r1 d n e)).
    { intros x v1 r1 e g Px X G. pose proof (pdF_ok l2 B2 z v1 r1 (S n) Hl E2) as J. unfold pdZ, pd_spec, pdF_spec in *. cbn [pairs]. rewrite Px.
      destruct (pdF l2 v1 r1 (S n)) as [[v' n']|].
      - destruct J as (Hz & w & P & N1 & W). split; [exact Hz|]. rewrite P. exists (x :: w). split; [reflexivity|]. split; [cbn [length]; lia|]. split; [intro Hp; exact Hp|].
        intros V C HV HC. rewrite X. cbn [fst snd]. split; [rewrite (G V HV); symmetry; exact W|lia].
      - destruct J as [J|J]; [left; exact J|right; rewrite J; reflexivity]. }
    clear IH. cbn [pdN].
    destruct a as [|[|a]]; [| |right; destruct b; reflexivity]; destruct b as [|[|[|b]]]; try (right; reflexivity).
    + destruct r; apply (F lin3k_phi.pC _ _ _ dc1 2); try reflexivity; try discriminate; try (rewrite dec_ok; lia);
        intros V ->; match goal with |- dc1 ?a = _ => destruct (dc_ok a) as (_ & -> & _) end; destruct (dc_ok v) as (E0 & E1 & E3 & E4); rewrite ?E0, ?E1, ?E3, ?E4; cbn [crN]; lia.
    + destruct r; apply (F lin3k_phi.pD _ _ _ dc0 3); try reflexivity; try discriminate;
        intros V ->; match goal with |- dc0 ?a = _ => destruct (dc_ok a) as (-> & _) end; destruct (dc_ok v) as (E0 & E1 & E3 & E4); rewrite ?E0, ?E1, ?E3, ?E4; cbn [crN]; lia.
    + apply (K lin3k_phi.pDp _ _ _ dc0); try reflexivity; [intros w V C; cbn [xvY]; f_equal; lia|].
      intros V ->. match goal with |- dc0 ?a = _ => destruct (dc_ok a) as (-> & _) end. rewrite dcr_ok. lia.
    + destruct r; apply (F lin3k_phi.pA _ _ _ dc3 3); try reflexivity; try discriminate;
        intros V ->; match goal with |- dc3 ?a = _ => destruct (dc_ok a) as (_ & _ & _ & ->) end; destruct (dc_ok v) as (E0 & E1 & E3 & E4); rewrite ?E0, ?E1, ?E3, ?E4; cbn [crN]; lia.
    + destruct r; apply (F lin3k_phi.pB _ _ _ dc2 4); try reflexivity; try discriminate; try (rewrite inc_ok; lia);
        intros V ->; match goal with |- dc2 ?a = _ => destruct (dc_ok a) as (_ & _ & -> & _) end; destruct (dc_ok v) as (E0 & E1 & E3 & E4); rewrite ?E0, ?E1, ?E3, ?E4; cbn [crN]; lia.
    + destruct r; apply (K lin3k_phi.pBp _ _ _ dc2); try reflexivity; try (intros w V C; cbn [xvY]; f_equal; lia);
        intros V ->; match goal with |- dc2 ?a = _ => destruct (dc_ok a) as (_ & _ & -> & _) end; destruct (dc_ok v) as (E0 & E1 & E3 & E4); rewrite ?E0, ?E1, ?E3, ?E4; cbn [crN]; lia.
Qed.
Definition pdRho (p : pdr) : N := match p with PD v r d m e _ => dc0 v + (4 * crN r + sdN (3 * ofn m) d + e) / 3 end.
Definition pdLen (p : pdr) : nat := match p with PD _ _ _ _ _ n => n end.
Lemma pdN_top B z : Nat.even (length B) = true ->
  match pdN (B ++ [z]) 0 c0 (Pp 0) 0 with
  | None => z <> O \/ pairs B = None
  | Some p => z = O /\ exists w, pairs B = Some w /\ pdLen p = length w /\ pdRho p = rhoW w
  end.
Proof.
  intro E. pose proof (pdN_ok (B ++ [z]) B z 0 c0 (Pp 0) 0 eq_refl E) as J. destruct (pdN (B ++ [z]) 0 c0 (Pp 0) 0) as [[v r d m e n]|]; [|exact J].
  destruct J as (Hz & w & P & N1 & W0 & W). split; [exact Hz|]. exists w. split; [exact P|]. split; [exact N1|].
  specialize (W0 ltac:(cbn; lia)). destruct (W 0 0 eq_refl eq_refl) as [W1 W2]. rewrite <- rhoY_eq. unfold rhoY, pdRho. destruct (xvY w 0 0) as [V C]. cbn [fst snd] in W1, W2. subst V.
  rewrite dv3_eq. destruct (dc_ok (3 * v + crN r)) as [-> _]. destruct (dc_ok v) as [-> _]. rewrite ofn_eq.
  assert (S1 : sdN (3 * N.of_nat m) d + e + 1 = C) by (destruct d as [k|k]; cbn [sdN sdZ] in *; rewrite ofn_eq; lia).
  replace (4 * (3 * v + crN r) + C - 1) with ((4 * v) * 3 + (4 * crN r + sdN (3 * N.of_nat m) d + e)) by lia. rewrite N.div_add_l by discriminate. reflexivity.
Qed.
Definition decodeY (D : list nat) (T : tailT) : option (fam * N) :=
  match D with
  | 2%nat :: D' =>
    match tail_lo T with
    | None =>
      if evl D' then
        match D' with
        | h :: B' => match pdN B' 0 c0 (Pp 0) 0 with
                     | Some p => Some (FO (pdLen p) T, odd_sW h (pdRho p) (pdLen p))
                     | None => None end
        | [] => None
        end
      else match pdN D' 0 c0 (Pp 0) 0 with Some p => Some (FE (pdLen p) T, pdRho p) | None => None end
    | Some _ => decodeW D T
    end
  | _ => None
  end.
Lemma decodeY_eq D T : decodeY D T = decodeW D T.
Proof.
  unfold decodeY, decodeW. destruct D as [|[|[|[|d]]] D']; try reflexivity. destruct (tail_lo T) as [lo|]; [reflexivity|].
  rewrite evl_eq, rev_append_rev, app_nil_r. destruct D' as [|z B _] using rev_ind; [reflexivity|].
  rewrite rev_app_distr, app_length. cbn [rev app length]. rewrite Nat.add_1_r, Nat.even_succ, <- Nat.negb_even. cbv zeta.
  rewrite rev_append_rev, app_nil_r, rev_involutive. destruct (Nat.even (length B)) eqn:E; cbn [negb].
  - pose proof (pdN_top B z E) as J. destruct (pdN (B ++ [z]) 0 c0 (Pp 0) 0) as [p|].
    + destruct J as (-> & w & P & -> & ->). rewrite P. reflexivity.
    + destruct z; [|reflexivity]. destruct J as [J|J]; [congruence|]. rewrite J. reflexivity.
  - destruct B as [|h B]; [discriminate E|]. cbn [length app] in *. rewrite Nat.even_succ, <- Nat.negb_even in E. apply negb_false_iff in E.
    pose proof (pdN_top B z E) as J. destruct (pdN (B ++ [z]) 0 c0 (Pp 0) 0) as [p|].
    + destruct J as (-> & w & P & -> & ->). rewrite P. reflexivity.
    + destruct z; [|reflexivity]. destruct J as [J|J]; [congruence|]. rewrite J. reflexivity.
Qed.

(* ---------- the fresh member test ---------- *)
Fixpoint findY (fuel p q : nat) (qN : N) : option nat :=
  match fuel with
  | O => None
  | S f => if Nat.ltb p q then if (3 + (qN - N.of_nat p) <=? LpN p) then Some p else findY f (S p) q qN else None
  end.
Lemma findY_eq fuel : forall p q, findY fuel p q (N.of_nat q) = findp fuel p q.
Proof.
  induction fuel as [|f IH]; intros p q; [exact eq_refl|]. cbn [findY findp].
  destruct (Nat.ltb_spec p q) as [H|H]; [|exact eq_refl].
  replace (3 + (N.of_nat q - N.of_nat p)) with (N.of_nat (3 + (q - p))) by lia. rewrite IH. exact eq_refl.
Qed.
Definition hd6 (Dg : list nat) : bool := match Dg with 2%nat :: O :: 1%nat :: O :: 1%nat :: O :: _ => true | _ => false end.
Definition memY (P : nat) (Dg : list nat) : bool :=
  if hd6 Dg then memOKQ P Dg else
  match findY 64 1 P (N.of_nat P) with
  | Some p => if Nat.leb 2 (P - p) then false else memOKQ P Dg
  | None => memOKQ P Dg
  end.
Lemma memY_eq P Dg : memY P Dg = memOKQ P Dg.
Proof.
  unfold memY. destruct (hd6 Dg) eqn:H6; [reflexivity|]. rewrite findY_eq. unfold memOKQ.
  destruct (findp 64 1 P) as [p|]; [|reflexivity]. destruct (Nat.leb_spec 2 (P - p)) as [H|H]; [|reflexivity].
  symmetry. apply andb_false_iff. right. destruct (list_nat_eqb Dg (freshW P p)) eqn:E; [|reflexivity]. exfalso.
  apply list_nat_eqb_eq in E. subst Dg. revert H6. unfold freshW. destruct (P - p)%nat as [|[|m]]; [lia|lia|]. cbn. discriminate.
Qed.
End lin3z09_reg.

Module lin3z09_cross.
(* Over the word map lin3z09_blkw.blkY (constant work per letter). *)
Import lin3r_rules lin3r_round lin3t_rules lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim lin3e0_sim7 lin3s4_sim
 lin3r2_halt lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_cont lin3r8_tab lin3s3_ret lin3s3_fdesc lin3r15_cont lin3r16_win lin3r19_jump lin3r20_round
 lin3r20_jumpc lin3r20_mtab lin3s7_blk lin3s7_cells lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e15_psi lin3e15_ucls lin3e15_cross
 lin3e15_inst lin3s10_lm lin3s11_tape lin3s11_frame lin3s14_ltape lin3e11_left lin3s17_cross lin3s17_fast lin3c7_cross lin3z09_blkw.
Set Warnings "-abstract-large-number".
Local Open Scope N_scope.
Definition okF1 (M : N) (x : ps) (r : option (N * N)) : option (N * N) :=
  match r with
  | None => None
  | Some (l, s) =>
    let l' := if M <=? l then l else 4 * l + 1 in
    match x with
    | pDp => if s =? 0 then Some (l', 4 * l) else None
    | pBp => if s =? 0 then Some (l', 2 * l - 1) else None
    | lin3k_phi.pA => if 1 <=? s then Some (l', s - 1) else None
    | pD => Some (l', if M <=? s then s else s + 3 * l)
    | pC => Some (l', if M <=? s then s else s + 2 * l)
    | pB => Some (l', if M <=? s then s else s + l - 1)
    end
  end.
Fixpoint okF (M : N) (w : list ps) : option (N * N) := match w with [] => Some (1, 0) | x :: v => okF1 M x (okF M v) end.

(* the saturated pair (lf, sf) against the exact one (l, sl) after k pairs *)
Definition satR (M k l sl lf sf : N) : Prop :=
  1 <= lf /\ sl < l /\ (lf = l \/ (M <= lf /\ lf <= l)) /\ (sf = sl \/ (sf <= sl /\ M <= sf + k)).
Lemma okF_ok M w : N.of_nat (length w) + 2 <= M ->
  match okGS w, okF M w with
  | Some (l, sl), Some (lf, sf) => satR M (N.of_nat (length w)) l sl lf sf
  | None, None => True
  | _, _ => False
  end.
Proof.
  induction w as [|x v IH]; intro HM; [cbn; unfold satR; lia|].
  cbn [length] in HM. specialize (IH ltac:(lia)). cbn [okGS okF length].
  destruct (okGS v) as [[l sl]|], (okF M v) as [[lf sf]|]; try contradiction; [|exact I].
  destruct IH as (H1 & H2 & H3 & H4).
  destruct x; cbn [okG1 okF1]; repeat match goal with
    | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b); try lia
    | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b); try lia
    end; try exact I; unfold satR; lia.
Qed.

Definition okSF (w : list ps) : bool := match okF (N.of_nat (length w) + 2) w with Some _ => true | None => false end.
Theorem okSF_eq w : okSF w = isS (okGS w).
Proof.
  unfold okSF, isS. pose proof (okF_ok (N.of_nat (length w) + 2) w ltac:(lia)) as H.
  destruct (okGS w) as [[l sl]|], (okF _ w) as [[lf sf]|]; try contradiction; reflexivity.
Qed.

Definition landZ (A : Z) (c : ucl) (P : nat) (r : N) : option (list ps * bool) :=
  if r mod 4 =? ub c then if RloG c P <=? r then
  let Y := (A - 4 * Z.of_N (r / 4) + uD c)%Z in
  if (0 <=? Y)%Z then
  let Yn := Z.to_N Y in
  if Yn mod 4 =? 0 then if Yn <? 2 * 4 ^ N.of_nat (S P) then
    let w := lowWL Yn P in
    let k := (P - length (uvi c))%nat in
    if pseq (skipn k w) (map unfz (uvi c)) then
      let u := firstn k w in
      if okSF (u ++ uvi c) then if okSF (u ++ uvo c) then Some (u, 4 ^ N.of_nat (S P) <=? Yn) else None else None
    else None
  else None else None else None else None else None.
Lemma landZ_imp A c P r x : landZ A c P r = Some x -> landW A c P r = Some x.
Proof.
  unfold landZ, landW. cbv zeta. rewrite lowWL_eq, !okSF_eq.
  repeat match goal with |- (if ?b then _ else None) = Some _ -> _ => destruct b; [|discriminate] end.
  cbn [andb]. exact (fun H => H).
Qed.

Definition kapZ (P : nat) : N := cellsW (blkY P (lin3e0_fastphi.LpF P - 3)).
Lemma kapZ_eq P : kapZ P = kapF P.
Proof. unfold kapZ, kapF. rewrite blkY_W2, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Definition APz (P : nat) : Z := (6 * Z.of_N (lin3e0_fastphi.LpF P) - 8 - 2 * Z.of_nat P - Z.of_N (kapZ P))%Z.
Definition KUz (P : nat) : Z := (24 * Z.of_N (lin3e0_fastphi.LpF P) - 6 * Z.of_nat P + 2 - 3 * Z.of_N (kapZ P))%Z.
Lemma APz_eq P : (1 <= P)%nat -> APz P = AP P.
Proof. intro HP. rewrite <- (APf_eq P HP). unfold APz, APf. rewrite kapZ_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
Lemma KUz_eq P : (1 <= P)%nat -> KUz P = KR P.
Proof. intro HP. rewrite <- (KUf_eq P HP). unfold KUz, KUf. rewrite kapZ_eq, lin3e0_fastphi.LpF_eq. reflexivity. Qed.
End lin3z09_cross.
