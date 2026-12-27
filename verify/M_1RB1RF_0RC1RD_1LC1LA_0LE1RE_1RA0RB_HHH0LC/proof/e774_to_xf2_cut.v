(* 29 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c1_to_z09_fold c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial
 d31_to_e16_pi d40_to_r20_jumpc e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e115_to_e362_gate
 e126_to_e402_gate e12_to_e17_bval e131_to_f44_vnil e16_to_e16_chk e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e208_to_e371_end e20_to_ex5_tie
 e213_to_e221_partial e221_to_e613_wide e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e233_mark e229_to_e302_slope
 e229_to_e549_four e232_to_e493_land e234_to_h08_back e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range
 e259_to_i38_budget e267_to_e581_range e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e290_to_e549_weight e305_to_e311_small
 e305_to_e312_root e305_to_e568_ratio e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law e36_to_e78_old
 e38_to_e579_speed e38_to_e772_index e395_to_e761_measure e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices e426_to_f44_endv e437_to_e566_core
 e445_to_i49_final e448_to_f23_slots e457_to_i08_pass e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e51_to_e111_item e51_to_e93_frz
 e522_to_e566_weight e536_to_e564_small e547_to_h17_limit e549_to_i12_two e558_to_h89_step e565_to_exv_law e570_to_e617_path e585_to_e684_depth
 e601_to_zh2_arm e610_to_h07_all e630_to_e674_lift e645_to_x17_dig e648_to_x93_return e652_to_i37_row e674_to_i47_put e678_to_e716_rear
 e687_to_x04_spent e697_to_h22_four e714_to_x04_gap e732_to_v12_mid e734_to_x03_tape e741_to_v11_wordall e74_to_e196_spill e758_to_i03_fold
 e83_to_e89_tokj e84_to_e714_step e89_to_e701_range e93_to_e612_life ex6_to_h24_blank ex6u_to_i31_tower f11_to_f80_f12_child f14_to_v16_word
 f15_to_w59_price f17_to_h93_rows h09_to_h50_depth h17_to_h17_e595_range h18_to_h32_touch h20_to_h30_restart h32_to_x21_row h92_to_x75_band
 h94_to_x28_fser i04_to_w08_occ m1_to_m2_reent v04_band_to_bsite.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation overV := lin3i36_visit.overV.

Module lin3e774_carry.
Import lin3e230_enter lin3e230_cost lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d25_train lin3d27_death
 lin3d28_dd lin3m2_ahalf lin3m3_child lin3e9_inv lin3e13_turn lin3e16_child lin3e17_val lin3e17_ret lin3e19_cert lin3e20_asc lin3e20_zone lin3e27_law
 lin3e774_merge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR lin3e570_row.rowPrice lin3e594_prefix.passGaps.
Theorem train_carry P s n G PE rhoE nE P0 ct P' s2 uf inc c g G2 g2 l r :
  merges P s n G rhoE nE -> PEof P=PE -> (4100 <= g)%N -> PE = S P0 ->
  childChk P0 rhoE (g - 4) ct = Some (P', s2, uf, inc, c) ->
  (Uout P0 + Kd P0 + Z.of_nat uf <= Z.of_nat G2)%Z ->
  Z.of_nat g2 = (Z.of_nat G2 - (Uout P0 + Kd P0 + Z.of_nat uf))%Z ->
  P' = (2 * PE + 1)%nat /\ PE = (S P + length (dtsN P) + 3)%nat /\
  cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat G) *>
        trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> WOv PE *> [S0]^^(c + G2) *> r)) -[tm]->+
  cfgR l (N.to_nat (inc + nE)) (enc (phiO P' (N.to_nat s2))) (tc t1 *> [S0]^^g2 *> r).
Proof.
  intros [Hr Run] M Hg EP HC HU Hg2.
  pose proof (Run g l (WOv PE *> [S0]^^(c + G2) *> r) Hg) as R1.
  rewrite M in R1. assert (EPE:PE=(S P+length (dtsN P)+3)%nat) by (rewrite dtsN_length;unfold PEof in M;lia).
  destruct (childChk_law _ _ _ _ _ _ _ _ _ HC) as (E1 & _).
  split; [lia|]. split; [exact EPE|].
  eapply progress_trans; [exact R1|].
  pose proof (childChk_run P0 rhoE (g - 4) ct P' s2 uf inc c l [] (N.to_nat nE) G2 g2 r HC ltac:(lia) ltac:(lia)) as R2.
  cbn [ls] in R2.
  pose proof (phiFN_eq (FE PE tE) (N.to_nat rhoE)) as EF. rewrite N2Nat.id in EF. rewrite EF. cbn [phiF fst].
  rewrite lin3d31_orbit.phiE_N, WOv_D7, lin3d31_orbit.phiO_N. rewrite EP.
  replace (N.to_nat (inc + nE)) with (N.to_nat inc + N.to_nat nE) by lia.
  exact R2.
Qed.
Theorem train_child P s n G Gs g gf Bs s1 n1 Ge rhoE nE ct s2 inc :
 1<=P -> Crosses P s n G Gs Bs s1 n1 Ge ->
 merges P s1 n1 Ge rhoE nE -> (4100<=g)%N ->
 childChk (2*P+3) rhoE (g-4) ct=Some (S (Pnx P),s2,4%nat,inc,debc (2*P+3)) ->
 (0<=thirdGap P gf)%Z -> (0<=U16' P)%Z ->
 forall l Rt, upAt P l s n G (denZ P [(Gs,Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) s2 (inc+nE)%N (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros H (_ & _ & R) EM Hg HC Hy HU l Rt.
 pose proof (train_carry P s1 n1 Ge (S (2*P+3)) rhoE nE (2*P+3) ct
   (S (Pnx P)) s2 4 inc (debc (2*P+3)) g (N.to_nat gf-debc (2*P+3)) (N.to_nat (Z.to_N (thirdGap P gf)))
   (ls l (btoks Bs)) (den Rt 0inf) EM ltac:(unfold PEof;lia) Hg eq_refl HC) as A.
 assert (J:(Z.of_nat (debc (2*P+3))+U16' P<=Z.of_N gf)%Z) by (unfold thirdGap in Hy;lia).
 destruct A as (_ & _ & W).
 - change (Z.of_nat 4) with 4%Z. unfold U16' in HU,J. clear - HU J. lia.
 - change (Z.of_nat 4) with 4%Z. pose proof (Z2N.id _ Hy) as E.
   unfold thirdGap,U16' in *. clear - HU J E. lia.
 - unfold upAt,denZ. cbn [runsZ]. rewrite trailRuns_den,denA_some by exact H.
   unfold runsB. rewrite sRuns_den,lin3d40_bridge.den_cons1.
   replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia).
   replace (debc (2*P+3)+(N.to_nat gf-debc (2*P+3))) with (N.to_nat gf) in W by (clear - HU J;lia).
   eapply evstep_progress_trans;[apply R|exact W].
Qed.
End lin3e774_carry.

Module lin3e774_entry.
Import lin3e41_tow lin3e230_enter lin3e237_value lin3e30_e2c lin3e276_trail lin3e35_cst lin3e276_value lin3e230_cost lin3r_rules lin3r_round
 lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e27_law lin3e276_enter lin3e525_tick lin3e530_ledger lin3e570_row
 lin3e594_prefix lin3e664_prefix lin3e665_align lin3e695_turn lin3e767_cross lin3e769_ready lin3e774_inside lin3e774_train lin3e774_carry.
Local Open Scope Z_scope.
Local Opaque KR rowPrice passGaps.
Theorem train_entry d r u z g gf s n Y :
 let P:=dP d in let x:=rowPrice d r u in
 viable d r -> durable d r u -> markedFrom d r u -> present d r u z ->
 trainPrice d x -> (4100<=g)%N -> slotReady P x g -> 0<=thirdGap P gf ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r u ->
 exists Bs j m, left_labels P (rowList d r u) (rowIn d r u) s n Bs /\ ge2 Bs /\
 measured_child P x g j m /\
 forall l Rt, upAt P l s n Y (denZ P [(passGaps d r u (u/2)++[sixGap P],Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) j m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros P x V Long Dig Pres Band Hg W U S0 R.
 pose proof (proj1 V) as D. pose proof (proj1 (proj2 V)) as Sz.
 destruct (to_slot d r u z s n Y V Long (proj1 (train_limits _ _ Sz Band)) Pres S0 R)
   as (Bs & a0 & b0 & Path & EBl & Due).
 destruct (train_merge d x _ _ _ _ _ a0 b0 D Sz Band (Dig u _ (le_n _) (le_n _)) Path Due)
   as (a & b & Rem & rho & m & X & M & O & Q).
 assert (HP:(2<=P)%nat) by exact (proj1 D).
 assert (Z0:left_labels P (rowList d r u) (rowIn d r u) s n Bs).
 { unfold left_labels,rowList. unfold rowIn.
   assert (Le:(u/2<=u)%nat) by (pose proof (Nat.Div0.mul_div_le u 2);lia).
   rewrite (drop_ledger _ _ _ (proj1 (proj2 D)) u (u/2)%nat P Le).
   unfold ledger,tagged. replace (S u-1)%nat with u by lia.
   rewrite map_map. exact EBl. }
 assert (Ep:PEof (dP d)=(2*S P+2)%nat) by (unfold PEof,P;lia).
 pose proof (proj1 M) as I. rewrite Ep in I,Q. fold P in M,O,Q.
 assert (J:(2*S P+2)%nat=S (pc3 P)) by (unfold pc3;lia).
 destruct (W (pc3 P) rho (g-4)%N J ltac:(unfold pc3;lia) I ltac:(clear - Hg;lia)
    ltac:(fold P;rewrite Q,N2Z.inj_sub by lia;reflexivity))
    as (ct & j & inc & HC & T).
 assert (Z1:(2*pc3 P+3)%nat=S (Pnx P)) by (unfold pc3,Pnx;lia).
 rewrite Z1 in HC,T.
 assert (HU:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 exists Bs,j,(inc+m)%N.
 refine (conj Z0 (conj (proj1 X) (conj (conj T (child_account P x g rho m ct j inc Hg O Q HC T)) _))).
 exact (train_child P s n Y _ g gf Bs a b _ rho m ct j inc
    ltac:(clear - HP;lia) X M Hg HC U HU).
Qed.
End lin3e774_entry.

Module lin3e774_pass.
Import lin3c9_glue lin3e41_tow lin3e103_asc lin3e230_cost lin3e257_div lin3r_round lin3e9_unit lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone
 lin3e223_place lin3e277_balance lin3e280_gap lin3e525_tick lin3e672_lean lin3e570_row lin3e530_ledger lin3e594_prefix lin3e664_prefix lin3e665_align
 lin3e695_turn lin3e768_pass lin3e769_ready lin3e774_inside lin3e774_entry.
Local Opaque token thirdGap bigToken.
Theorem train_parent d r u z g gf R v T :
 let P:=dP d in let x:=rowPrice d r u in let h:=u/2 in
 viable d r -> durable d r u -> markedFrom d r u -> present d r u z ->
 trainPrice d x -> (4100<=g)%N -> slotReady P x g -> (0<=thirdGap P gf)%Z ->
 walks (Pnx P) (further P x g gf) [] R v T ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,Some gf)] R
   ((passGaps d r (S u) h++[backGap P x g],None,None)::v) T.
Proof.
 intros P x h V Long Dig Pres Band Hg Check U Child X Y s n S0 E B l F.
 assert (Er:(Z.of_N Y-Z.of_N (lin3e9_unit.bOf (S P) s)=rowIn d r u)%Z) by (rewrite B;fold P;ring).
 destruct (train_entry d r u z g gf s n Y V Long Dig Pres Band Hg Check U S0 Er)
   as (Bs & j & m & Labels & Ge & M & Path).
 pose proof (proj1 M) as J.
 assert (A:(Z.of_N (Z.to_N (thirdGap P gf))-Z.of_N (lin3e9_unit.bOf (S (Pnx P)) j)=further P x g gf)%Z).
 { unfold further. rewrite Z2N.id by exact U. rewrite (measured_bill P x _ _ _ M). reflexivity. }
 specialize (Child (Z.of_N (bigToken j m)) (Z.to_N (thirdGap P gf)) j m J eq_refl ltac:(lia)).
 rewrite N2Z.id in Child.
 destruct (Child (ls l (btoks Bs)) (FinS_ls l _ F)) as (Us & b & R0 & Run & Ge2 & W & Gap).
 exists (Us++Bs),b,R0. split.
 - refine (progress_trans _ _ _ _ (Path l R) _).
   unfold Walk in Run |- *. rewrite btoks_app,ls_app. exact Run.
 - split;[apply Forall_app;exact (conj Ge2 Ge)|]. split;[exact W|].
   rewrite gapsR_app,Gap,<-E,N2Z.id.
   pose proof (proj2 (proj2 M)) as Pay.
   change (Z.of_N (bigToken j m)=token P x g) in Pay.
   unfold backGap. rewrite <-Pay,N2Z.id.
   pose proof (restore_row _ _ _ _ _ _ (bigToken j m) (runsZ (Pnx P) v T) Labels) as Eq.
   unfold lin3e280_gap.restored,rowList,rowIn in Eq.
   rewrite drop_ledger in Eq by (pose proof (proj1 (proj2 (proj1 V)));pose proof (Nat.Div0.mul_div_le u 2);lia).
   exact Eq.
Qed.
End lin3e774_pass.

Module lin3f83_kind.
Import lin3e233_pass lin3e740_finish Individual62 ES_v3 lin3e11_dom lin3e17_val List Arith Lia NArith ZArith Bool lin3e0_fastphi lin3e714_reserve
 lin3e136_foldv lin3e740_train lin3e740_end lin3e707_train lin3e707_cost lin3e111_int lin3e714_step lin3e714_train lin3f10_guard lin3e626_kind
 lin3e126_foldz lin3e93_sweep lin3f27_far lin3f75_vend lin3e105_skel ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e653_start.horizonX lin3e107_sweep.vfrzX vmk vend p4
 lin3e111_marg.BQ.
Theorem far_train3 r P hh q p b s :
 (1<=r)%Z -> trainRoom P q p -> margin r (p4 P) KE hh q b s ->
 exists a q',vsweepV s (finalItems P p)=Some a /\
  margin r (p4 P) KV hh q' (rN (N.of_nat (finishPay P))) a /\ q+p+4<=q'<=q+p+8.
Proof.
 intros Pos Room H. set (kk:=KE) in *. assert (J:kk<>KV) by discriminate. destruct (far_units r P kk hh q p b s Pos Room J H) as (u & T & F).
 destruct Room as (L & D & Q & U).
 assert (Y:q+p+5<=limit P).
 { unfold limit in *. rewrite Nat.pow_2_r in U|-*. nia. }
 pose proof (big_price P ltac:(lia)) as B.
 assert (E:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 pose proof (small_cost P (q+p+2) ltac:(lia) ltac:(unfold limit in Y;lia)) as C.
 assert (X:exists k' h' q',kend (kk,hh,q+p+2,2) true (rN (N.of_nat (finishPay P)))
   =Some (k',h',q',rN (N.of_nat (finishPay P))) /\ q+p+4<=q'<=q+p+8).
 { unfold kk. cbn [kend Nat.ltb Nat.leb Nat.eqb orb]. do 3 eexists. split;[reflexivity|lia]. }
 destruct X as (k' & h' & q' & Ke & Sz).
 assert (EK:k'=KV /\ h'=hh) by (unfold kk in Ke;cbn [kend Nat.ltb Nat.leb Nat.eqb orb] in Ke;inversion Ke;auto).
 destruct EK as [EK1 EK2].
 destruct (bank_end r (p4 P) kk hh (q+p+2) u (N.of_nat (finishPay P)) k' h' q'
   Pos C B ltac:(lia) J F ltac:(lia) ltac:(lia) Ke) as (d & O & G).
 exists d,q'. split;[|subst k' h';exact (conj G Sz)].
 change (match vobj s (lastObj p (finishPay P)) with |Some x=>Some x |None=>None end=Some d).
 cbn [lastObj vobj]. rewrite T,O. reflexivity.
Qed.
Lemma vendV_head Hd q I g k' Hd' q' I' :
 vendV (KE,Hd,q,I) g=Some (k',Hd',q',I') -> (length Hd=1 -> length Hd'=0) /\ (length Hd=0 -> length Hd'=1).
Proof.
 intro E. destruct Hd as [|hd [|i l]];cbn [vendV] in E;
 repeat match type of E with context[if ?c then _ else _] => destruct c end;
 try discriminate;inversion E;subst;cbn [length];split;intro;try reflexivity;try discriminate.
Qed.
Lemma vtrain_after3 r P h1 q1 p a :
 rOK r -> 128<=P -> p<=P -> 64<=q1 -> q1+p+3<=limit P ->
 margin r (p4 P) KE h1 q1 4 a ->
 exists d h' q',vobjZ a (ZV (dtsN (S p)) (N.of_nat (finishPay P)))=Some d /\
 margin r (p4 P) KE h' q' (rN (N.of_nat (finishPay P))) d /\ q1+p+2<=q'<=q1+p+4 /\
 (h1=1 -> h'=0) /\ (h1=0 -> h'=1).
Proof.
 intros R0 L LP Q Y F. pose proof R0 as [R1 _].
 pose proof (big_price P L) as B.
 destruct (bank_marker r (p4 P) KE h1 q1 4 a (6*LpF p) R1
   (small_cost P q1 L ltac:(unfold limit in Y;lia)) B Q ltac:(discriminate)
   F (N2Z.is_nonneg _) (proj2 (six_bound p P LP))) as (d0 & E & H).
 rewrite six_res in H.
 destruct (scale_six r P KE h1 p R1 L ltac:(discriminate) LP (S q1) d0 ltac:(lia) ltac:(lia) H)
   as (u & Train & Next).
 pose proof (small_cost P (S q1+p) L ltac:(unfold limit in Y;lia)) as C.
 assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (vend_e2 r (p4 P) h1 (S q1+p) 2 u (N.of_nat (finishPay P)) R0 B ltac:(lia) ltac:(lia) Next)
    as (d & h' & q' & O & Good & Sz).
 exists d,h',q'. split;[|split;[exact Good|split;[lia|]]].
 - cbn [vobjZ dtsN vtrain]. rewrite E,Train. exact O.
 - destruct u as [[[uk uh] uq] uI]. destruct d as [[[dk dh] dq] dI].
   destruct Next as [(Ek & Lu & _) _]. destruct Good as [(_ & Ld & _) _]. subst uk.
   pose proof (vendV_head _ _ _ _ _ _ _ _ O) as [HA HB]. rewrite Lu in HA,HB. rewrite Ld in HA,HB. exact (conj HA HB).
Qed.
Definition endKind (kind:suffixKind) (hh:nat) (k':kd) (h':nat) : Prop :=
 match kind with
 | DeathTrain => k'=KV /\ h'=hh
 | PlainB => k'=K1 /\ h'+hh=1
 | FrozenV => k'=KE /\ h'=hh
 | _ => False
 end.
End lin3f83_kind.

Module lin3f39_wake.
Import lin3e51_sweepv lin3e107_sweep lin3r_rules lin3e17_val lin3e0_fastphi lin3e107_cfold lin3e714_reserve lin3e105_skel lin3e51_wakef lin3e741_train
 lin3e93_frz lin3e98_frz0 lin3e740_end lin3e707_train lin3e707_cost lin3e111_int lin3e714_step lin3e714_train lin3f10_guard lin3f14_frozen
 lin3e93_sweep.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e653_start.horizonX vfrzX vmk vend p4 lin3e111_marg.BQ.
Definition wakes s p g a :=
 forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep a W' G' /\
 cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS a W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
 n'+clS a W'+N.to_nat G'+length (fbL p g)=n+clS s W+N.to_nat G+length (fzBL p (Nfz p+g)).
Lemma wake_join s p g a st :
 wakes s p g a -> vobjX a (OT (dtsN p) (N.of_nat g))=Some st ->
 StepOKC s (fun r => fzB p ([S0]^^(Nfz p+g) *> r)) (length (fzBL p (Nfz p+g))) st.
Proof.
 intros Wk E W G Rp l n r.
 destruct (Wk W G Rp l n r) as (W1 & G1 & n1 & Rep1 & Run1 & Len1).
 destruct (vobjXC_ok _ _ _ E W1 G1 Rep1 l n1 r) as (W2 & G2 & n2 & Rep2 & Run2 & Len2).
 exists W2,G2,n2. split;[exact Rep2|]. split.
 - eapply evstep_trans;[exact Run1|].
   cbn [objsV] in Run2. rewrite dts_dtsN,Nat2N.id in Run2. exact Run2.
 - rewrite fbL_len in Len1. cbn [olen1] in Len2. rewrite Nat2N.id in Len2. lia.
Qed.
Lemma train_after r P h1 q1 p a :
 rOK r -> 128<=P -> p<=P -> 64<=q1 -> q1+p+3<=limit P ->
 margin r (p4 P) KE h1 q1 4 a ->
 exists d,vobjX a (lastTrain P p)=Some d /\
 margin r (p4 P) K1 h1 (q1+p+3) (rN (N.of_nat (finishPay P))) d.
Proof.
 intros R0 L LP Q Y F. pose proof R0 as [R1 _].
 pose proof (big_price P L) as B.
 destruct (bank_marker r (p4 P) KE h1 q1 4 a (6*LpF p) R1
   (small_cost P q1 L ltac:(unfold limit in Y;lia)) B Q ltac:(discriminate)
   F (N2Z.is_nonneg _) (proj2 (six_bound p P LP))) as (d0 & E & H).
 rewrite six_res in H.
 destruct (scale_six r P KE h1 p R1 L ltac:(discriminate) LP (S q1) d0 ltac:(lia) ltac:(lia) H)
   as (u & Train & Next).
 pose proof (small_cost P (S q1+p) L ltac:(unfold limit in Y;lia)) as C.
 assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (end_false r (p4 P) h1 (S q1+p) u (N.of_nat (finishPay P)) R0 B ltac:(lia) ltac:(lia) Next)
    as (d & O & Good).
 exists d. split.
 - cbn [lastTrain vobjX vobj dtsN vtrain]. rewrite E,Train. exact O.
 - replace (q1+p+3) with (S q1+p+2) by lia. exact Good.
Qed.
End lin3f39_wake.

Module lin3f84_kind.
Import lin3e683_fold lin3k_phi lin3b2_rle lin3e107_cfold lin3e714_reserve lin3e136_foldv lin3e111_marg lin3e51_wakef lin3f39_nil lin3e741_wake
 lin3e471_wake lin3e471_margin lin3e98_frz0 lin3e740_train lin3e740_end lin3e714_train lin3f10_guard lin3e626_kind lin3e133_vlife lin3e133_foldv
 lin3f44_vnil lin3e93_sweep lin3f39_wake lin3f44_endv lin3e105_skel lin3f83_kind.
Local Opaque lin3e27_geo.lam2 lin3e573_order.valueAt lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e653_start.horizonX lin3e107_sweep.vfrzX vmk vend p4 BQ.
Theorem far_end_train4 r P hh q p b s R :
 rOK r -> trainRoom P q p -> suffix DeathTrain p=den R 0inf ->
 margin r (p4 P) KE hh q b s ->
 exists obj len st q' b',StepOKC s obj len st /\ obj 0inf=den R 0inf /\
  (0<=p4 P)%Z /\ margin r (p4 P) KV hh q' b' st /\ q+p+4<=q'<=q+p+8 /\ (Z.of_nat len<=6*p4 P)%Z.
Proof.
 intros R0 Room Tail H.
 destruct (far_train3 r P hh q p b s ltac:(unfold rOK in R0;lia) Room H) as (a & q' & V & M & Sz).
 do 2 eexists. exists a,q'. eexists.
 split;[exact (sweep_lawCV _ _ _ V)|]. split.
 - rewrite <-Tail,<-(proj1 (rear_matches p _ _ (trainItem p (finishPay P)))). reflexivity.
 - split;[rewrite p4_eq;apply Z.pow_nonneg;lia|split;[exact M|split;[exact Sz|apply lin3f78_len.train_len;unfold trainRoom in Room;lia]]].
Qed.
Theorem wake_end4 r P hh y b p s R :
 rOK r -> 128<=p -> p+2<=P -> 66<=y -> y+p+5<=limit p -> hh<=1 ->
 suffix PlainB p=den R 0inf -> margin r (p4 P) KE hh y b s ->
 exists obj len st h' q' b',StepOKC s obj len st /\ obj 0inf=den R 0inf /\
  margin r (p4 P) K1 h' q' b' st /\ y+p+3<=q'<=y+p+4 /\ h'+hh=1 /\ (Z.of_nat len<=6*p4 P)%Z.
Proof.
 intros R0 L LP Q U Hh Tail H. pose proof R0 as [R1 _].
 assert (Room:trainRoom P y p) by (unfold trainRoom;lia).
 pose proof (wake_space _ _ _ Room) as [L0 U0].
 assert (Y:y+p+5<=limit P).
 { unfold limit in *. pose proof (Nat.pow_le_mono_l (4*p+16) (4*P+16) 2 ltac:(clear - LP;lia)). lia. }
 pose proof (big_price P ltac:(lia)) as Big.
 destruct (bounds_r r (p4 P) KE hh y b s R0 Big ltac:(lia) H) as (m & M & B & C).
 assert (Obj:forall g,fzB (S p) ([S0]^^g *> 0inf)=den R 0inf).
 { intro g. rewrite lin3e44_reach.zeros_blank,<-Tail. reflexivity. }
 destruct s as [[[k hd] j] I]. destruct H as [(-> & Len & -> & _) _].
 unfold keep in C. cbn [isV] in C.
 destruct hd as [|h [|i l]];cbn [length] in Len;subst hh;[| |lia].
 - destruct (nil_pick y I m M B) as (h0 & Hh0 & NH & Uniq).
   destruct (nil_margin y I (S p) m h0 M B L0 Hh0 NH) as (Low & High & Cost & Next & Ratio).
   set (a:=(KE,[h0],y,(nil_value y I-Z.of_nat (6*Lp (S p)))%Z):sst) in *.
   assert (F:margin r (p4 P) KE 1 y 4 a).
   { split.
     - unfold a,fits. rewrite nil_res by lia. unfold new_res,bokP.
       destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
     - exists (frzM KE m (frzroom KE (S p))). split;[exact Next|].
       rewrite Ratio. unfold keep,frzM. cbn [isV].
       lin3xs6_rel.resc. }
   destruct (train_after r P 1 y p a R0 ltac:(clear - L LP;lia) ltac:(clear - LP;lia) ltac:(clear - Q;lia) ltac:(clear - Y;lia) F) as (d & E & Good).
   exists (fun rr => fzB (S p) ([S0]^^(Nfz (S p)+finishPay P) *> rr)),(length (fzBL (S p) (Nfz (S p)+finishPay P))),d.
   exists 1,(y+p+3). eexists. split;[|split;[apply Obj|split;[exact Good|split;[lia|split;[reflexivity|apply lin3f78_len.plain_len;lia]]]]].
   apply (wake_join _ _ _ a);[|exact E].
   intros W G Rp.
   destruct (counted_nil y (S p) I (finishPay P) ltac:(lia) ltac:(lia) Low High Cost W G Rp) as (h & _ & NH' & Run).
   rewrite (Uniq h NH') in Run. exact Run.
 - destruct (head_margin _ _ _ (S p) _ M B L0) as (H1 & Low & High & Cost & Next & Ratio).
   assert (F:margin r (p4 P) KE 0 (S y) 4 (woke y (S p) I)).
   { split.
     - unfold woke,fits. rewrite head_res. unfold new_res,bokP.
       destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
     - exists (frzM KE m (frzroom KE (S p))). split;[exact Next|].
       unfold keep,frzM in *. cbn [isV] in *.
       lin3xs6_rel.resc. }
   destruct (train_after r P 0 (S y) p _ R0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as (d & E & Good).
   exists (fun rr => fzB (S p) ([S0]^^(Nfz (S p)+finishPay P) *> rr)),(length (fzBL (S p) (Nfz (S p)+finishPay P))),d.
   exists 0,(S y+p+3). eexists. split;[|split;[apply Obj|split;[exact Good|split;[lia|split;[reflexivity|apply lin3f78_len.plain_len;lia]]]]].
   apply (wake_join _ _ _ (woke y (S p) I));[|exact E].
   intros W G Rp.
   exact (counted_head y (S p) I h (finishPay P) ltac:(lia) H1 Low High Cost W G Rp).
Qed.
Theorem end_v4 r P hh y b p s R :
 rOK r -> 128<=p -> p+2<=P -> 66<=y -> y+p+5<=limit p -> hh<=1 ->
 suffix FrozenV p=den R 0inf -> margin r (p4 P) KE hh y b s ->
 exists obj len st h' q' b',StepOKC s obj len st /\ obj 0inf=den R 0inf /\
  margin r (p4 P) KE h' q' b' st /\ y+p+2<=q'<=y+p+5 /\ h'=hh /\ (Z.of_nat len<=6*p4 P)%Z.
Proof.
 intros R0 L LP Q U Hh Tail H. pose proof R0 as [R1 _].
 assert (Room:trainRoom P y p) by (unfold trainRoom;(clear - L LP Q U;lia)).
 pose proof (wake_space _ _ _ Room) as [L0 U0].
 assert (Y:y+p+5<=limit P).
 { unfold limit in *. pose proof (Nat.pow_le_mono_l (4*p+16) (4*P+16) 2 ltac:(lia)). lia. }
 pose proof (big_price P ltac:(lia)) as Big.
 destruct (bounds_r r (p4 P) KE hh y b s R0 Big ltac:(lia) H) as (m & M & B & C).
 destruct (fzV_fzW (S p) ltac:(lia)) as (YY & EY & FW).
 assert (Obj:forall g,fzW (S p) YY ([S0]^^g *> 0inf)=den R 0inf).
 { intro g. rewrite lin3e44_reach.zeros_blank,<-FW,<-Tail. reflexivity. }
 destruct s as [[[k hd] j] I]. destruct H as [(-> & Len & -> & _) _].
 unfold keep in C. cbn [isV] in C.
 destruct hd as [|h [|i l]];cbn [length] in Len;subst hh;[| |lia].
 - destruct (nil_pick y I m M B) as (h0 & Hh0 & NH & Uniq).
   destruct (nil_margin y I (S p) m h0 M B L0 Hh0 NH) as (Low & High & Cost & Next & Ratio).
   set (a:=(KE,[h0],y,(nil_value y I-Z.of_nat (6*Lp (S p)))%Z):sst) in *.
   assert (F:margin r (p4 P) KE 1 y 4 a).
   { split.
     - unfold a,fits. rewrite nil_res by lia. unfold new_res,bokP.
       destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
     - exists (frzM KE m (frzroom KE (S p))). split;[exact Next|].
       rewrite Ratio. unfold keep,frzM. cbn [isV].
       lin3xs6_rel.resc. }
   destruct (vtrain_after3 r P 1 y p a R0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as (d & h' & q' & E & Good & Sz & HA & _).
   exists (fun rr => fzW (S p) YY ([S0]^^(NV (S p)+finishPay P) *> rr)),(length (fzWL (S p) YY (NV (S p)+finishPay P))),d.
   exists h',q'. eexists. split;[|split;[apply Obj|split;[exact Good|split;[lia|split;[exact (HA eq_refl)|apply (lin3f78_len.frozen_len P p YY EY);lia]]]]].
   apply (wakeV_join _ _ _ _ a);[|exact E].
   intros W G Rp.
   destruct (counted_vnil (S p) YY ltac:(lia) EY y I (finishPay P) ltac:(lia) Low High Cost W G Rp) as (h & _ & NH' & Run).
   rewrite (Uniq h NH') in Run. exact Run.
 - destruct (head_margin _ _ _ (S p) _ M B L0) as (H1 & Low & High & Cost & Next & Ratio).
   assert (F:margin r (p4 P) KE 0 (S y) 4 (woke y (S p) I)).
   { split.
     - unfold woke,fits. rewrite head_res. unfold new_res,bokP.
       destruct (Nat.even (bres I));repeat split;try reflexivity;right;left;auto.
     - exists (frzM KE m (frzroom KE (S p))). split;[exact Next|].
       unfold keep,frzM in *. cbn [isV] in *.
       lin3xs6_rel.resc. }
   destruct (vtrain_after3 r P 0 (S y) p _ R0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) F) as (d & h' & q' & E & Good & Sz & _ & HA).
   exists (fun rr => fzW (S p) YY ([S0]^^(NV (S p)+finishPay P) *> rr)),(length (fzWL (S p) YY (NV (S p)+finishPay P))),d.
   exists h',q'. eexists. split;[|split;[apply Obj|split;[exact Good|split;[lia|split;[exact (HA eq_refl)|apply (lin3f78_len.frozen_len P p YY EY);lia]]]]].
   apply (wakeV_join _ _ _ _ (woke y (S p) I));[|exact E].
   intros W G Rp.
   exact (counted_vhead (S p) YY ltac:(clear - L;lia) EY y I h (finishPay P) H1 Low High Cost W G Rp).
Qed.
Theorem far_end_d4 r P kind hh y b N s R :
 rOK r -> 128<=N -> N+2<=P -> 66<=y -> y+N+5<=limit N -> hh<=1 -> farOKd kind KE ->
 suffix kind N=den R 0inf -> margin r (p4 P) KE hh y b s ->
 exists obj len st r' X' k' h' q' b',StepOKC s obj len st /\ obj 0inf=den R 0inf /\
  rOK r' /\ (0<=X')%Z /\ margin r' X' k' h' q' b' st /\ y+N+2<=q'<=y+N+8 /\ endKind kind hh k' h' /\ (Z.of_nat len<=6*p4 P)%Z.
Proof.
 intros R0 L LP Q U Hh OK Tail H.
 assert (X0:(0<=p4 P)%Z) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 destruct kind;cbn [farOKd] in OK;try contradiction.
 - destruct (far_end_train4 r P hh y N b s R R0 ltac:(unfold trainRoom;lia) Tail H)
     as (obj & len & st & q' & b' & Run & E & _ & M & Sz & Ln).
   exists obj,len,st,r,(p4 P). exists KV,hh,q',b'.
   split;[exact Run|]. split;[exact E|]. split;[exact R0|]. split;[exact X0|]. split;[exact M|]. split;[lia|split;[split;reflexivity|exact Ln]].
 - destruct (wake_end4 r P hh y b N s R R0 L LP Q U Hh Tail H)
     as (obj & len & st & h' & q' & b' & Run & E & M & Sz & HH & Ln).
   exists obj,len,st,r,(p4 P). exists K1,h',q',b'.
   split;[exact Run|]. split;[exact E|]. split;[exact R0|]. split;[exact X0|]. split;[exact M|]. split;[lia|split;[split;[reflexivity|exact HH]|exact Ln]].
 - destruct (end_v4 r P hh y b N s R R0 L LP Q U Hh Tail H)
     as (obj & len & st & h' & q' & b' & Run & E & M & Sz & HH & Ln).
   exists obj,len,st,r,(p4 P). exists KE,h',q',b'.
   split;[exact Run|]. split;[exact E|]. split;[exact R0|]. split;[exact X0|]. split;[exact M|]. split;[lia|split;[split;[reflexivity|exact HH]|exact Ln]].
Qed.
End lin3f84_kind.

Module lin3f83_class.
Import lin3e93_sweep lin3f83_kind.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps p4 lin3e111_marg.BQ
 lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow
 lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e653_find.limitAt.
Definition kinds8 (kd:lin3e93_sweep.kd) (hd:nat) : Prop :=
 (kd=KV /\ hd=0) \/ (kd=K1 /\ hd=1) \/ (kd=KE /\ hd=0).
Lemma endKind_kinds8 kind kd hd : endKind kind 0 kd hd -> kinds8 kd hd.
Proof.
 unfold kinds8. destruct kind;cbn [endKind];intro H;[contradiction| | | ].
 - left. exact H.
 - right. left. split;[tauto|lia].
 - right. right. exact H.
Qed.
End lin3f83_class.

Module lin3h52_tower.
Import lin3r_rules Znumtheory Zpow_facts lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h09_side lin3h12_route lin3h17_e512_turn
 lin3e41_tow lin3e20_zone lin3e42_fast lin3h17_e546_gate lin3h18_cycle lin3h52_chain.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR lin3e530_ledger.inputAt lin3e257_exit.exitR.
Lemma amt_call ka u : @amtD true ka (2*S u+2)=@lin3h22_values.amountAt true ka u.
Proof.
 rewrite (@amtD_eq true). unfold lin3h22_values.amountAt.
 replace (2*S u+2-2) with (2*u+2) by lia. reflexivity.
Qed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation overRow := lin3e570_chain.overRow.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation amt ka := (fun u=>@lin3h22_values.amountAt true ka u).
Theorem tower_runG n FbN tail (d:ldat) W U K h q z t a p y b e g v (mid:Q*tape) :
 let ka:=level n in let r:=@lin3h22_values.amountAt true ka 0 in let D:=2*S (thirdDate h)+2 in
 7<=ka -> (0<q -> roomAtO true n (2*D+3+4*(4*q)-1)) ->
 @rootLimit true ka (2*(D+8*q)+3) -> @lin3h18_cycle.rowReady true ka D (@refund true ka (D-2)) ->
 dP d=Pnx (upperP ka) -> lin3x17_row.rowRect d W (amt ka) U K -> 8+4*(h+q)<=U -> 4+2*(h+q)<=K ->
 overRow d r h z t ->
 routeActionsD (Pnx (dP d)) (childClock d r) h q a p y t b e g v ->
 (38*p4 e<=Z.of_nat y)%Z ->
 irrFar n FbN a p y tail (2*D+3) (@rowD true ka D z) mid ->
 exists w (dst:Q*tape), mid -[tm]->* dst /\
  irrFar n FbN b e g tail (2*(D+8*q)+3) (@rowD true ka (D+8*q) w) dst /\
  overRow d r (h+q) w v /\
  @lin3h18_cycle.rowReady true ka (D+8*q) (@refund true ka (D+8*q-2)) /\
  (Z.of_nat y-24*p4 e<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros ka r D K7 Room L Y EP R HU HK O T Res Far.
 assert (RA:RegA (dP d)) by exact (proj1 (proj2 R)).
 destruct (lin3h50_lift.route_chainD d r h q z t a p y b e g v RA
   (fun i Hi=>lin3ex6u_c_h50_bridge.rect_paid d W (amt ka) U K R i ltac:(lia) ltac:(lia)) O T) as (w & A & O').
 rewrite EP in A.
 assert (E:forall i, i<4*q -> rowIn d r (thirdDate h+i)=@amtD true ka (D+2*i)).
 { intros i Hi. unfold D. replace (2*S (thirdDate h)+2+2*i) with (2*S (thirdDate h+i)+2) by lia.
   rewrite amt_call. symmetry.
   exact (lin3ex6u_c_h50_bridge.rect_input d W (amt ka) U K R (thirdDate h+i) ltac:(unfold lin3e565_seed.thirdDate;lia)). }
 destruct (lin3h52_chain.root_runG n FbN tail (4*q) (rowIn d r) (thirdDate h) D a p y z b e g w mid K7
   ltac:(intro Hq;apply Room;lia) ltac:(lia)
   ltac:(replace (2*(D+2*(4*q))+3) with (2*(D+8*q)+3) by lia;exact L) Y E A Res Far) as (dst & Run & Far2 & Y2 & Lo & Hi).
 replace (D+2*(4*q)) with (D+8*q) in Far2,Y2 by lia.
 exists w,dst. exact (conj Run (conj Far2 (conj O' (conj Y2 (conj Lo Hi))))).
Qed.
End lin3h52_tower.

Module lin3i37_inst.
Import Znumtheory Zpow_facts lin3b2_rle lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3e41_fin lin3h16_e511_scale lin3h17_e512_turn
 lin3h17_e546_gate lin3h18_touch lin3h22_values lin3h30_ladder lin3h36_four.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Lemma third_ten c : thirdDate (13*4^c-3)=13*4^(S c)-3.
Proof. unfold thirdDate. rewrite Nat.pow_succ_r'. pose proof (Nat.pow_nonzero 4 c ltac:(lia)). lia. Qed.
Section Rows.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Fixpoint rowsTen (i c:nat) : rowsT :=
 match c with 0 => [] | S c' => (dsc i,lin3i27_grow.baseT n d2 dsc i,13*4^c'-3)::rowsTen (S i) c' end.
Lemma moved_ten c : forall i, lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 dsc i c) 10=rowsTen i c.
Proof.
 induction c as [|c IH];intro i;[reflexivity|].
 cbn [lin3i27_grow.rowsUp lin3h53_stack.moved rowsTen]. rewrite (IH (S i)),lin3i27_grow.rows_cnt.
 f_equal. f_equal. pose proof (Nat.pow_nonzero 4 c ltac:(lia)). lia.
Qed.
End Rows.
Lemma amt_callG ka D : @lin3h52_chain.amtD true ka D=callAmount ka D (@lin3h17_e512_turn.refund true ka (D-2)).
Proof. unfold lin3h52_chain.amtD,callAmount. reflexivity. Qed.
Lemma lined_d3 ka a b c : 7<=ka -> linedUp (lin3e41_fin.d3K ka a b c).
Proof.
 intro K. destruct (lin3e695_line.second_lined ka (PeanoNat.Nat.lt_le_incl _ _ K)) as (_ & H1 & T & q & Rm & E).
 exact (lin3e695_line.from_params _ _ _ _ T q (lin3e316_wide.wide_middle ka a b c ltac:(lia)) H1 eq_refl eq_refl eq_refl Rm E).
Qed.
Import lin3e93_sweep lin3e34_tr lin3e288_reserve lin3e525_tick lin3h51_adm lin3h40_route.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation towerV := lin3i36_visit.towerV.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation lam3 := lin3e39_inst.lam3.
Local Notation kap3K := lin3e39_inst.kap3K.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Lemma call_input ka a b c u : 7<=ka -> RLt ka (4*S (S u)+3) ->
 lin3i36_line.callG (ka-4) u=rowIn (lin3e41_fin.d3K ka a b c) (@lin3h22_values.amountAt true ka 0) u.
Proof.
 intros K L. assert (El:level (ka-4)=ka) by (unfold level;lia).
 unfold lin3i36_line.callG. rewrite El.
 rewrite <-(amt_callG ka (2*u+4)).
 replace (2*u+4) with (2*S u+2) by lia. rewrite lin3h52_tower.amt_call.
 assert (L0:RLt ka (4*S (S 0)+3)) by (refine (@lin3h17_e546_cut.prior_limit true ka _ _ ltac:(lia) _ L);lia).
 pose proof (@lin3ex6u_c_h22_values.amount_value true ka u ltac:(lia) L) as A.
 pose proof (@lin3ex6u_c_h22_values.amount_value true ka 0 ltac:(lia) L0) as A0.
 apply (lin3h50_bridge.vL_inj lam3 (kap3K ka));[pose proof lin3h36_four.lam3_sixteen;(clear - H;lia)|].
 unfold rowIn. change (dlam (lin3e41_fin.d3K ka a b c)) with (lamT 1). change (dkap (lin3e41_fin.d3K ka a b c)) with (kapT ka 1).
 rewrite <-lin3e41_fin.lam3_T,<-lin3e41_fin.kap3K_T.
 rewrite lin3h50_bridge.vL_input,A,A0.
 pose proof (lin3h30_ladder.wt_add 0 u) as W. cbn [Nat.add] in W. rewrite W. ring.
Qed.
Lemma tv_rect' d r W x U K l P g m M1 P' g' M :
 lin3x17_row.rowRect d W x U K -> x 0=r -> P=dP d -> (forall v, v<m -> g v=rowIn d r v) -> thirdDate M1<=m ->
 8+4*M1<=U -> 4+2*M1<=K ->
 towerV l (Pnx (dP d)) (childClock d r) M1 P' g' M -> towerV ((d,r)::l) P g m P' g' M.
Proof. intros R E. subst r. exact (lin3i37_row.tv_rect d W x U K l P g m M1 P' g' M R). Qed.
Lemma call_amount ka a b c u : 7<=ka -> RLt ka (4*S (S u)+3) ->
 callAmount ka (2*u+4) (@lin3h17_e512_turn.refund true ka (2*u+4-2))=
 rowIn (lin3e41_fin.d3K ka a b c) (@lin3h22_values.amountAt true ka 0) u.
Proof.
 intros K L.
 rewrite <-(amt_callG ka (2*u+4)).
 replace (2*u+4) with (2*S u+2) by lia. rewrite lin3h52_tower.amt_call.
 assert (L0:RLt ka (4*S (S 0)+3)) by (refine (@lin3h17_e546_cut.prior_limit true ka _ _ ltac:(lia) _ L);lia).
 pose proof (@lin3ex6u_c_h22_values.amount_value true ka u ltac:(lia) L) as A.
 pose proof (@lin3ex6u_c_h22_values.amount_value true ka 0 ltac:(lia) L0) as A0.
 apply (lin3h50_bridge.vL_inj lam3 (kap3K ka));[pose proof lin3h36_four.lam3_sixteen;(clear - H;lia)|].
 unfold rowIn. change (dlam (lin3e41_fin.d3K ka a b c)) with (lamT 1). change (dkap (lin3e41_fin.d3K ka a b c)) with (kapT ka 1).
 rewrite <-lin3e41_fin.lam3_T,<-lin3e41_fin.kap3K_T.
 rewrite lin3h50_bridge.vL_input,A,A0.
 pose proof (lin3h30_ladder.wt_add 0 u) as W. cbn [Nat.add] in W. rewrite W. ring.
Qed.
End lin3i37_inst.

Module lin3h56_five.
Import lin3e20_zone lin3e213_train lin3e229_hit lin3e230_cost lin3e536_flow lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e525_tick
 lin3e526_scan lin3e537_cross lin3e520_gaps lin3e521_scale lin3e551_read lin3e558_quiet lin3e560_gap lin3e560_bank lin3e564_receipt lin3e564_small
 lin3e570_row lin3e570_quiet lin3e570_slots lin3e570_lift lin3e570_block lin3e570_chain lin3e572_start lin3e572_short lin3e566_core lin3e537_drive
 lin3e233_mark lin3e281_clear lin3e582_route lin3e582_path lin3e552_scan lin3e583_lift lin3e583_block lin3e583_four lin3e93_sweep lin3h50_lift
 lin3h50_depth lin3h56_fact.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation z3 := lin3e233_train.z3.
Local Notation scales3 := lin3e233_mark.scales3.
Local Notation scales4 := lin3e240_guard.scales4.
Local Notation finalSize := lin3e242_limit.finalSize.
Local Notation tokT := lin3h11_token.tokT.
Local Notation gapT := lin3h11_token.gapT.
Local Notation creditOf C x v p :=
 (Z.to_nat (lin3e242_fall.credit4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v))
    (lin3e306_contact.contact_mass C x (lin3e306_descend.left_gap C v)))).
Local Notation restOf C x v p g :=
 (Z.to_nat (lin3e242_fall.rest4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v)) g)).
Lemma seed_short C v : narrowSeed C v -> lin3e306_gap.short_gap C v.
Proof. intros [A B]. split;[exact A|]. lia. Qed.
Lemma row_contactD d r i N p y v :
 let P:=dP d in let q:=PEof P in
 RegA P -> spacing P p -> loneAdmission d r -> narrowSeed P v -> 1<=N -> finalSize q p<=i ->
 coveredD i P (rowIn d r) N 0 false (S p) y (singleton P v) ->
 strongPrice (dbHeight P p) (creditOf P r v p) /\
 routeAtD P (rowIn d r 0) false (S p) y (singleton P v) true (finalSize q p) (restOf P r v p y)
   (fresh (creditOf P r v p)) /\
 present d r 1 (fresh (creditOf P r v p)).
Proof.
 intros P q R S0 A N0 HN Cap C.
 assert (Sc:scales4 q p) by (unfold spacing,lin3e240_guard.scales4,q in *;lia).
 pose proof (lin3e537_drive.final_drive d r v R A (seed_short _ _ N0)) as Dr.
 destruct (lone_range d r A) as (_ & X0 & X1).
 assert (Y:strongPrice (dbHeight P p) (creditOf P r v p)).
 { refine (proj2 (C 0 false (S p) y (singleton P v) ltac:(lia) _) eq_refl [] [] P r v p eq_refl eq_refl Dr Sc R X0 X1 Cap).
   repeat split;reflexivity. }
 split;[exact Y|]. split.
 - exact (lin3h12_route.frozenD P r [] [] P r v p y Dr Sc).
 - apply fresh_present.
   apply (fresh_stock (dP d) (dM d) _ (dbHeight P p) R (max_width d (proj1 (proj1 A))));[|exact (proj1 Y)].
   unfold dbHeight,lin3e371_end.endHeight,spacing,PEof,P in *. lia.
Qed.
Lemma route_choiceD d r rs x g gf p b :
 let P:=dP d in let j:=S (Pnx P) in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 let tok:=tokT [d] [s] r p in
 5<=P -> scanned d r rs -> lastPaid P r rs=x -> (4100<=g)%N -> route P x g ->
 (4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (0<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z -> scales3 j p ->
 shortPath d [] s [] r /\
 routeAtD P r true (S (S p)) b [lvOf P s] false (3+z3 j p) (gapT [d] [s] r p b)
   [lvOf P (empty_row d r s (Z.to_N tok))] /\
 observed P r [lvOf P s] [lvOf P (empty_row d r s (Z.to_N tok))].
Proof.
 intros P j s tok U B <- F J R [A D] Sc.
 unfold P in J,R. rewrite (proj2 (proj2 B)) in J,R.
 assert (T:shortPath d [] s [] r).
 { split;[|exact (conj U (conj R D))]. exact (conj B (conj (conj eq_refl F) (conj J A))). }
 split;[exact T|]. split.
 - exact (lin3h12_route.exitD P r d [] s [] p b eq_refl T Sc).
 - eapply keeping;[reflexivity|exact (proj1 B)].
Qed.
Theorem route_fiveD d r i N p y v :
 let P:=dP d in let q:=PEof P in let j:=S (Pnx P) in
 let e1:=finalSize q p in let e2:=3+z3 j (p+q) in
 5<=P -> RegA P -> spacing P p -> loneAdmission d r -> initialBill d r ->
 5<=N -> e2<=i -> narrowSeed P v ->
 coveredD i P (rowIn d r) N 0 false (S p) y (singleton P v) ->
 exists w tok g,strongPrice (S (z3 j (p+q))) tok /\ emptySlots d r 5 (N.of_nat (tok-2)) w [] /\
   routeActionsD P (rowIn d r) 0 5 false (S p) y (singleton P v) false e2 g w.
Proof.
 intros P q j e1 e2 U R S0 A (F & L & B) HN Cap N0 C.
 assert (Cap1:e1<=i) by (unfold e1,e2,lin3e242_limit.finalSize,lin3e233_train.z3 in *;lia).
 destruct (row_contactD d r i N p y v R S0 A N0 ltac:(lia) Cap1 C) as (Y & T0 & Pr).
 set (cr:=creditOf P r v p) in *. set (g1:=restOf P r v p y) in *.
 destruct (row_three d r 1 (N.of_nat (cr-2)) (fresh cr) true e1
    (fun u V=>F u ltac:(lia)) Pr eq_refl) as (s & W & J & T & D).
 rewrite (row_slots d r 1 _ eq_refl) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z9. rewrite T in Z9.
 assert (Z0:s=[lvOf P (rowList d r 4,sixGap P,Some (feeAt d r 1),Some (savedAt d r 1 (N.of_nat (cr-2))))]) by exact Z9.
 clear Z9.
 assert (C1:(4100<=feeAt d r 1)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r 4 (F 4 ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 pose proof (price_cap d r 1 (F 1 ltac:(clear;lia))) as K.
 pose proof (low_contact P p cr (rowPrice d r 1) (rowPrice d r 2) R S0 Y
    ltac:(unfold P;lia) (price_cap d r 2 (F 2 ltac:(lia)))) as X.
 assert (Sc:scales3 j (p+q)) by (unfold spacing,lin3e233_mark.scales3,j,q,PEof,Pnx in *;(clear - P S0;lia)).
 destruct (route_choiceD d (rowIn d r 4) (rowList d r 4) (rowPrice d r 4)
    (feeAt d r 1) (savedAt d r 1 (N.of_nat (cr-2))) (p+q) g1 U Q (proj1 (price_position d r 4 M))
    C1 L B X Sc) as (SP & V & O1).
 assert (A3:routeActionsD P (rowIn d r) 0 4 false (S p) y (singleton P v) true e1 g1 s).
 { exists true,e1,g1,(fresh cr). split;[exact T0|].
   exact (proj2 (rows_still _ _ _ _ _ _ _ _ _ g1 W)). }
 set (s0:=(rowList d r 4,sixGap P,Some (feeAt d r 1),Some (savedAt d r 1 (N.of_nat (cr-2))))) in *.
 set (tok:=tokT [d] [s0] (rowIn d r 4) (p+q)) in *.
 assert (I0:strongPrice (S (z3 j (p+q))) (Z.to_nat tok)).
 { refine (proj1 (C 4 true e1 g1 s ltac:(lia) A3) eq_refl d [] s0 [] (p+q) Z0 eq_refl eq_refl SP Sc Cap). }
 set (w:=[lvOf P (empty_row d (rowIn d r 4) s0 (Z.to_N tok))]) in *.
 assert (V1:routeAtD P (rowIn d r 4) true e1 g1 s false e2 (gapT [d] [s0] (rowIn d r 4) (p+q) g1) w)
   by (rewrite Z0;exact V).
 assert (O2:observed P (rowIn d r 4) s w) by (rewrite Z0;exact O1).
 destruct (read_cleared d s0 (rowIn d r 4) tok _ I0) as (m & y0 & E & B0).
 assert (H:stocked (dP d) (dM d) w).
 { pose proof (fresh_stock (dP d) (dM d) y0 (S (z3 j (p+q))) R (max_width d (proj1 (proj1 A)))
     ltac:(unfold lin3e233_train.z3,j,Pnx,P;(clear - P U q;lia)) (proj1 B0)) as M0.
   unfold stocked. change (visible w) with (visible [lvOf (dP d) (empty_row d (rowIn d r 4) s0 (Z.to_N tok))]).
   rewrite E. exact M0. }
 pose proof (hold_row d r 4 s w (proj1 (proj2 (proj1 (proj1 A)))) J O2 H) as P5.
 exists w,y0,(gapT [d] [s0] (rowIn d r 4) (p+q) g1). split;[exact B0|]. split.
 - exact (conj P5 (conj (row_clock _ _ _ _ _ P5 (ex_intro _ m E)) eq_refl)).
 - apply (lin3h12_route.actions_joinD _ _ 4 0 1 _ _ _ _ true e1 g1 s _ _ _ _ A3).
   exists false,e2,(gapT [d] [s0] (rowIn d r 4) (p+q) g1),w. split;[exact V1|]. repeat split;reflexivity.
Qed.
Lemma route_narrowD d r z y :
 let P:=dP d in let G:=N.of_nat (y-2) in
 RegA P -> spacing (Pnx P) z -> S (Pnx P)+2<=z -> strongPrice z y ->
 routePaid d r 0 -> routeGate d r 5 G /\ narrowSeed (Pnx P) (sentAt d r 5 G).
Proof.
 intros P G R S1 Hz Y [F L].
 destruct (price_cap d r 5 (F 5 ltac:(unfold localDate;lia))) as [X U].
 destruct (price_cap d r 6 (F 6 ltac:(unfold localDate;lia))) as [W J].
 assert (Q:(0<=hitValue P (rowPrice d r 8) (Z.of_N (feeAt d r 5)) /\
   2*hitValue P (rowPrice d r 8) (Z.of_N (feeAt d r 5))<=5*4^Z.of_nat (2*S P+2))%Z).
 { exact (conj (proj1 L) (proj1 (proj2 L))). }
 destruct (narrow_return P z y (rowPrice d r 5) (rowPrice d r 6)
    (rowPrice d r 8) (feeAt d r 5) R S1 Hz Y X U W J (proj1 Q) (proj2 Q))
    as [M N].
 split;[|exact N]. split;[exact F|]. split;[exact L|].
 change (p4 (S (Pnx P))<=2*thirdGap (dP d) (savedAt d r 5 G))%Z in M.
 pose proof (four_pos (S (Pnx P))). lia.
Qed.
Theorem route_nineD d r i N p y v :
 let P:=dP d in let q:=PEof P in let j:=S (Pnx P) in let e2:=3+z3 j (p+q) in
 RegA P -> spacing P p -> loneAdmission d r -> initialBill d r -> routePaid d r 0 ->
 5<=N -> e2<=i -> narrowSeed P v ->
 coveredD i P (rowIn d r) N 0 false (S p) y (singleton P v) ->
 exists z u g,narrowSeed (Pnx P) u /\ overRow d r 0 z (singleton (Pnx P) u) /\
   routeActionsD P (rowIn d r) 0 9 false (S p) y (singleton P v) false e2 g z.
Proof.
 intros P q j e2 R S0 A F L HN Cap N0 C.
 assert (U:5<=P) by (pose proof (proj1 (proj1 R));lia).
 destruct (route_fiveD d r i N p y v U R S0 A F HN Cap N0 C) as (w & tok & g & Y & E & W).
 destruct (route_narrowD d r (S (z3 j (p+q))) tok R
   ltac:(unfold spacing,lin3e233_train.z3,j,q,PEof,Pnx,P in *;lia)
   ltac:(unfold spacing,lin3e233_train.z3,j,q,PEof,Pnx,P in *;lia) Y L) as [G N1].
 destruct (route_birthD d r _ w false e2 g R G N1 E) as (z & V & D).
 exists z,(sentAt d r 5 (N.of_nat (tok-2))),g. split;[exact N1|]. split.
 - unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv d r 0 L))). exact D.
 - exact (lin3h12_route.actions_joinD _ _ 5 0 4 _ _ _ _ _ _ _ _ _ _ _ _ W V).
Qed.
End lin3h56_five.

Module lin3i27_life.
Import Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3e93_sweep lin3h05_origin lin3h09_side lin3h12_route lin3e560_gap lin3e233_train lin3e41_tow
 lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_limit lin3e242_fall lin3e306_contact lin3e520_gaps lin3h30_ladder lin3e537_cross lin3e20_zone
 lin3e223_place lin3h15_e504_hist lin3h17_e512_turn lin3h17_e546_gate lin3h22_values lin3e42_fast lin3e583_four lin3e583_block lin3e570_row
 lin3e570_chain lin3e570_ready lin3e565_seed lin3h53_stack lin3h56_fact lin3h56_five lin3h56_stack.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation z3 := lin3e233_train.z3.
Local Notation singleton := lin3e572_start.singleton.
Local Notation fresh := lin3e520_gaps.fresh.
Local Notation spacing := lin3e521_scale.spacing.
Local Notation dbHeight := lin3e521_scale.dbHeight.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation initialBill := lin3e583_four.initialBill.
Local Notation present := lin3e570_row.present.
Local Notation rowRect := lin3x17_row.rowRect.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation RLk := (@lin3h17_e546_gate.rootLimit true).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Definition lineOK (n:nat) (d2:ldat) (W:Z) (U K h N:nat) : Prop :=
 let ka:=level n in let D:=2*S (thirdDate h)+2 in
 7<=ka /\ (forall Q, Q<=2*D+3+16*N+1 -> roomAtO true n Q) /\
 RLk ka (2*(D+8*N)+3) /\ dP d2=Pnx (upperP ka) /\ rowRect d2 W (amF ka) U K /\
 8+4*(h+N+2)<=U /\ 4+2*(h+N+2)<=K.
Theorem irr_coverD n d2 W U K FbN tail (l:rowsT) P0 f0 u0 h M c z y0 t a p y mid :
 let ka:=level n in let N:=cnt l M in let D:=2*S (thirdDate h)+2 in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linkedC l P0 f0 u0 M ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<=N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 (38*p4 c<=Z.of_nat y)%Z ->
 lin3h09_side.irrFar n FbN a p y tail (2*D+3) (rowK ka D z) mid ->
 coveredD c P0 f0 (u0+M) u0 a p y t.
Proof.
 intros ka N D (K7 & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein Res Far.
 assert (HD:D=22+8*h) by (unfold D,thirdDate;lia).
 assert (RA:RegA (dP d2)) by exact (proj1 (proj2 R)).
 set (Nr:=2*D+3+16*N+1).
 pose proof (lin3ex6_early.far_coveredD n FbN tail (2*D+3) Nr a p y _ mid c ltac:(clear;lia) (Room Nr (le_n _)) Res Far) as C0.
 pose proof (cover_extD c _ _ (@due true ka) Nr (2*D+3) a p y _
   (fun u _=>eq_sym (lin3h52_chain.due_lineT ka u)) C0) as C1.
 assert (E:forall k, k<=4*N -> rowIn d2 (amK ka) (thirdDate h+k)=@lin3h52_chain.amtD true ka (D+2*k)).
 { intros k Hk. unfold D. replace (2*S (thirdDate h)+2+2*k) with (2*S (thirdDate h+k)+2) by lia.
   rewrite lin3h52_tower.amt_call. symmetry.
   exact (lin3ex6u_c_h50_bridge.rect_input _ _ _ _ _ R (thirdDate h+k) ltac:(unfold thirdDate;lia)). }
 pose proof (@lin3h56_root.cover_rootD true ka c Nr (4*N) D (thirdDate h) (rowIn d2 (amK ka)) a p y z
   ltac:(clear - K7 ka;lia) ltac:(clear - D;lia)
   ltac:(replace (2*(D+2*(4*N))+3) with (2*(D+8*N)+3) by (clear - D N;lia);exact Lim) Y E ltac:(unfold Nr;(clear - D N;lia)) C1) as C2.
 fold ka in EP2. rewrite <-EP2 in C2.
 pose proof (cover_childD d2 (amK ka) c (thirdDate h+4*N) (h+N) h a p y z y0 RA
   ltac:(unfold thirdDate;lia) (lin3h53_stack.rect_paidN _ _ _ _ _ (h+N) R ltac:(lia) ltac:(lia)) O C2) as C3.
 apply (stack_coverD l c P0 f0 u0 M y0 t a p y Lk St). rewrite EP. fold N.
 apply (cover_shiftD c _ (childClock d2 (amK ka)) (botF l f0) N h (botU l u0));[|exact C3].
 intros i Hi. symmetry. exact (Ein i Hi).
Qed.
Theorem irr_stackD n d2 W U K FbN tail (l:rowsT) P0 f0 u0 h q z y0 t a p y b e g v (mid:Q*tape) :
 let ka:=level n in let N:=cnt l q in let D:=2*S (thirdDate h)+2 in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 t -> linked l P0 f0 u0 q ->
 botP l P0=Pnx (dP d2) ->
 (forall i, i<N -> botF l f0 (botU l u0+i)=childClock d2 (amK ka) (h+i)) ->
 routeActionsD P0 f0 u0 q a p y t b e g v ->
 (38*p4 e<=Z.of_nat y)%Z ->
 lin3h09_side.irrFar n FbN a p y tail (2*D+3) (rowK ka D z) mid ->
 exists w y1 (dst:Q*tape), mid -[tm]->* dst /\
  lin3h09_side.irrFar n FbN b e g tail (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l q) y1 v /\
  readyK ka (D+8*N) /\
  (Z.of_nat y-24*p4 e<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros ka N D (K7 & Room & Lim & EP2 & R & HU & HK) Y O St Lk EP Ein T Res Far.
 destruct (stack_chainD l P0 f0 u0 q y0 t a p y b e g v Lk St T) as (y1 & A & St1).
 rewrite EP in A. fold N in A.
 pose proof (actions_shiftD _ _ (childClock d2 (amK ka)) _ _ h _ _ _ _ _ _ _ _ Ein A) as A'.
 destruct (lin3h52_tower.tower_runG n FbN tail d2 W U K h N z y0 a p y b e g y1 mid K7
   (fun _=>Room (2*D+3+4*(4*N)-1) ltac:(lia)) Lim Y EP2 R ltac:(lia) ltac:(lia) O A' Res Far)
   as (w & dst & Run & Far2 & O2 & Y2 & Lo & Hi).
 exists w,y1,dst. exact (conj Run (conj Far2 (conj O2 (conj St1 (conj Y2 (conj Lo Hi)))))).
Qed.
Local Notation creditOf C x v p :=
 (Z.to_nat (lin3e242_fall.credit4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v))
    (lin3e306_contact.contact_mass C x (lin3e306_descend.left_gap C v)))).
Theorem irr_life n d2 W U K FbN tail (l:rowsT) dn rn h z y0 p y v (mid:Q*tape) :
 let ka:=level n in let P:=dP dn in let ef:=3+z3 (S (Pnx P)) (p+PEof P) in
 let N:=cnt l 9 in let D:=2*S (thirdDate h)+2 in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 (singleton P v) -> linkedC l P (rowIn dn rn) 0 9 ->
 botP l P=Pnx (dP d2) ->
 (forall i, i<=N -> botF l (rowIn dn rn) (botU l 0+i)=childClock d2 (amK ka) (h+i)) ->
 RegA P -> spacing P p -> loneAdmission dn rn -> initialBill dn rn -> routePaid dn rn 0 -> narrowSeed P v ->
 (38*p4 ef<=Z.of_nat y)%Z ->
 lin3h09_side.irrFar n FbN false (S p) y tail (2*D+3) (rowK ka D z) mid ->
 exists w y1 u g (dst:Q*tape), mid -[tm]->* dst /\
  lin3h09_side.irrFar n FbN false ef g tail (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l 9++[(dn,rn,0)]) y1 (singleton (Pnx P) u) /\
  narrowSeed (Pnx P) u /\ readyK ka (D+8*N) /\
  (Z.of_nat y-24*p4 ef<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros ka P ef N D H Y O St Lk EP Ein R S0 A F L N0 Res Far.
 pose proof (irr_coverD n d2 W U K FbN tail l P (rowIn dn rn) 0 h 9 ef z y0 _ false (S p) y mid H Y O St Lk EP Ein Res Far) as C.
 destruct (route_nineD dn rn ef 9 p y v R S0 A F L ltac:(lia) (le_n _) N0 C) as (z' & u & g & N1 & O' & V).
 destruct (irr_stackD n d2 W U K FbN tail l P (rowIn dn rn) 0 h 9 z y0 _ false (S p) y false ef g z' mid
   H Y O St (linkedC_linked _ _ _ _ _ Lk) EP (fun i Hi=>Ein i ltac:(fold N;lia)) V Res Far)
   as (w & y1 & dst & Run & Far2 & O2 & St2 & Y2 & Lo & Hi).
 exists w,y1,u,g,dst. split;[exact Run|]. split;[exact Far2|]. split;[exact O2|].
 split;[exact (stack_snoc _ _ _ _ _ _ _ St2 O')|]. exact (conj N1 (conj Y2 (conj Lo Hi))).
Qed.
Theorem irr_touch n d2 W U K FbN tail (l:rowsT) dn rn h z y0 p y v (mid:Q*tape) :
 let ka:=level n in let P:=dP dn in let e1:=lin3e242_limit.finalSize (PEof P) p in
 let N:=cnt l 1 in let D:=2*S (thirdDate h)+2 in
 lineOK n d2 W U K h N -> readyK ka D ->
 overRow d2 (amK ka) h z y0 -> stackOver l y0 (singleton P v) -> linkedC l P (rowIn dn rn) 0 1 ->
 botP l P=Pnx (dP d2) ->
 (forall i, i<=N -> botF l (rowIn dn rn) (botU l 0+i)=childClock d2 (amK ka) (h+i)) ->
 RegA P -> spacing P p -> loneAdmission dn rn -> narrowSeed P v ->
 (38*p4 e1<=Z.of_nat y)%Z ->
 lin3h09_side.irrFar n FbN false (S p) y tail (2*D+3) (rowK ka D z) mid ->
 exists w y1 g (dst:Q*tape), mid -[tm]->* dst /\
  lin3h09_side.irrFar n FbN true e1 g tail (2*(D+8*N)+3) (rowK ka (D+8*N) w) dst /\
  overRow d2 (amK ka) (h+N) w y1 /\ stackOver (moved l 1) y1 (fresh (creditOf P rn v p)) /\
  strongPrice (dbHeight P p) (creditOf P rn v p) /\ present dn rn 1 (fresh (creditOf P rn v p)) /\
  readyK ka (D+8*N) /\
  (Z.of_nat y-24*p4 e1<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros ka P e1 N D H Y O St Lk EP Ein R S0 A N0 Res Far.
 pose proof (irr_coverD n d2 W U K FbN tail l P (rowIn dn rn) 0 h 1 e1 z y0 _ false (S p) y mid H Y O St Lk EP Ein Res Far) as C.
 destruct (row_contactD dn rn e1 1 p y v R S0 A N0 (le_n _) (le_n _) C) as (Pr & T0 & Pres).
 destruct (irr_stackD n d2 W U K FbN tail l P (rowIn dn rn) 0 h 1 z y0 _ false (S p) y true e1 _ _ mid
   H Y O St (linkedC_linked _ _ _ _ _ Lk) EP (fun i Hi=>Ein i ltac:(fold N;lia))
   (ex_intro _ true (ex_intro _ e1 (ex_intro _ _ (ex_intro _ _ (conj T0 (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))))))
   Res Far) as (w & y1 & dst & Run & Far2 & O2 & St2 & Y2 & Lo & Hi).
 exists w,y1. eexists. exists dst. exact (conj Run (conj Far2 (conj O2 (conj St2 (conj Pr (conj Pres (conj Y2 (conj Lo Hi)))))))).
Qed.
End lin3i27_life.

Module lin3i34_ten.
Import Znumtheory Zpow_facts lin3e41_tow lin3h30_ladder lin3e20_zone lin3e223_place lin3h22_values lin3e41_fin lin3e38_lvl lin3e42_fast lin3h32_rows
 lin3h57_corner lin3i31_tower lin3i25_sizes.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma t_big ka : (9<=ka)%nat -> (64<=4^(ka-6))%nat.
Proof.
 intro K. replace (ka-6)%nat with (3+(ka-9))%nat by lia. rewrite Nat.pow_add_r.
 pose proof (Nat.pow_nonzero 4 (ka-9) ltac:(lia)). change (4^3)%nat with 64%nat. lia.
Qed.
Lemma corner_wide t : (1<=t)%nat -> coefAt (208*t+48) (104*t+24)<=wt (210*t+48).
Proof.
 intro T.
 assert (P:P2 0 0 1) by (unfold P2;cbn;lia).
 pose proof (coef_sharp (208*t+48) (104*t+24) ltac:(lia)) as F.
 pose proof (under_wt 0 0 (2*(104*t+24)) (2*t) (208*t+48) 1 _ P F ltac:(lia)) as Y.
 rewrite Z.mul_1_l in Y. apply (Z.le_trans _ _ _ Y). apply wt_mono. lia.
Qed.
Local Opaque lin3h22_values.amountAt.
Lemma regA_row ka J : (3<=ka)%nat -> lin3e42_fast.RegA (rowP (Pnx (lin3e223_place.upperP ka)) J).
Proof.
 intro K. change (Pnx (lin3e223_place.upperP ka)) with (lin3e38_lvl.PL ka 2). rewrite rowP_PL.
 exact (lin3e42_fast.regA_PL ka _ K).
Qed.
Lemma dsc_size ka j : dP (dscG ka j)=rowP (Pnx (lin3e223_place.upperP ka)) (S j).
Proof.
 change (Pnx (lin3e223_place.upperP ka)) with (lin3e38_lvl.PL ka 2). rewrite rowP_PL.
 destruct j as [|j];[reflexivity|]. cbn [dscG]. rewrite row_size. f_equal. lia.
Qed.
Import lin3h17_e546_gate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Notation rowRect := lin3x17_row.rowRect.
Theorem two_wide ka kc jc kk : (9<=ka)%nat ->
 rowRect (d3K ka kc jc kk) (W2 ka) (fun u=>am ka u) (208*4^(ka-6)+48) (104*4^(ka-6)+24).
Proof.
 intros K. pose proof (t_big ka ltac:(lia)) as T.
 assert (R:rowRect (d3K ka 17 17 0) (W2 ka) (fun u=>am ka u) (208*4^(ka-6)+48) (104*4^(ka-6)+24)).
 { apply (lin3i31_cert.two_rectJ ka (848*4^(ka-6)) _ _ (210*4^(ka-6)+48) K).
   - intros Q HQ. exact (lin3i34_line.root_wide ka Q K HQ).
   - lia.
   - lia.
   - lia.
   - apply corner_wide. lia. }
 exact R.
Qed.
Import lin3e221_loop.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem line_ten n kc jc kk h N :
 let ka:=level n in
 (9<=ka)%nat -> (h+N+2<=52*4^(ka-6))%nat ->
 lin3i27_life.lineOK n (d3K ka kc jc kk) (W2 ka) (208*4^(ka-6)+48) (104*4^(ka-6)+24) h N.
Proof.
 intros ka K H. pose proof (t_big ka ltac:(lia)) as T.
 assert (EL:ka=(n+4)%nat) by (unfold ka,level;lia).
 unfold lin3i27_life.lineOK. fold ka. cbv zeta.
 split;[lia|]. split.
 { intros Q HQ. apply lin3i34_line.room_wide;[lia|]. replace (n-2)%nat with (ka-6)%nat by lia.
   unfold lin3e565_seed.thirdDate in HQ. lia. }
 split.
 { apply lin3i34_line.root_wide;[exact K|]. unfold lin3e565_seed.thirdDate. lia. }
 split;[reflexivity|]. split;[exact (lin3i34_ten.two_wide ka kc jc kk K)|]. lia.
Qed.
End lin3i34_ten.

Module lin3f61_toll.
Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e41_tow lin3e41_fin lin3e227_upper lin3e550_first lin3e566_law lin3e570_row lin3e653_start
 lin3e597_mass lin3e565_tail lin3e768_choose lin3e565_seed.
Local Open Scope Z_scope.
Local Opaque lamT kapT thirdBase horizonX tollL.
Lemma third_start k : (6<=k)%nat ->
 vL (lamT 2) (kapT k 2) (thirdValue k 0)=thirdBase k.
Proof.
 intro K. pose proof (computed_second k K) as X.
 pose proof (proj1 (proj2 (second_before_root k _ ltac:(lia) X))) as B.
 pose proof (third_tail (horizonX k) ltac:(lia)) as T. unfold thirdDate in T.
 assert (J:(0<thirdLength (horizonX k))%nat) by lia.
 rewrite <-(formula_regular k _ 0 ltac:(lia) X J),(mass_regular k _ 0 ltac:(lia) X J).
 unfold thirdPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
Lemma extra_off k :
 tollL (PL k 3)<=rowPrice (d4K k 0 0 0) (thirdValue k 0) (horizonY k) -> extra k=false.
Proof.
 intro H. unfold extra,missing. cbv zeta. change (dP (d4K k 0 0 0)) with (PL k 3).
 rewrite (proj2 (Z.ltb_ge _ _) H). apply Bool.andb_false_r.
Qed.
End lin3f61_toll.

Module lin3f68_mark.
Import lin3e41_tow lin3e653_find lin3e659_bound lin3e573_order lin3e9_unit.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdBase lin3e227_upper.tollL Z.pow lin3e35_kap.P0K.
Lemma marker_pos d r u : (0<u/2)%nat -> valueAt d r u 0<=AP (dP d) -> (0<wideMarker d r u)%nat.
Proof.
 intros U V. unfold wideMarker.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (L & E & Good).
 destruct (boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as [|w];[exfalso|lia].
 destruct E as [E|E];[lia|]. apply Z.leb_gt in E. lia.
Qed.
End lin3f68_mark.

Module lin3h78_wide.
Import Znumtheory Zpow_facts lin3d25_window lin3e9_unit lin3b1_jump lin3e227_upper lin3e38_lvl lin3e38_sz lin3h36_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma toll_form n : RegSz n -> 3*tollL n=32*4^Z.of_nat n-9*Z.of_nat n-20.
Proof.
 intro R. unfold tollL. pose proof (lin3e38_sz.UK_R n R) as U. pose proof (lin3e38_sz.L_A n R) as A.
 revert U A. generalize (lin3d25_window.UoN n) (lin3s6_kd.KdC n) (Z.of_N (LpN n)) (4^Z.of_nat n). intros. lia.
Qed.
Lemma ap_form n : RegSz n -> AP n=8*4^Z.of_nat n-3*Z.of_nat n-12.
Proof.
 intro R. rewrite (lin3e127_toti.AP_R n R). pose proof (lin3e38_sz.L_A n R) as A.
 revert A. generalize (Z.of_N (LpN n)) (4^Z.of_nat n). intros. lia.
Qed.
Lemma rapid_e4 ka w : (3<=ka)%nat -> lin3e318_three.rapid (e4 ka w).
Proof.
 intro K. exact (conj (lin3e658_general.quick_scale 1) (conj (lin3e305_room.kap_all ka 2 K)
   (lin3e318_ratio.toll_ratio (PL ka 3) (lin3e38_lvl.regPL ka 3 K)))).
Qed.
End lin3h78_wide.

Module lin3i23_rows.
Import lin3e39_inst lin3e41_tow lin3e227_upper lin3e570_row lin3e584_row lin3e584_plan lin3e763_facts lin3e318_ratio lin3e311_kappa lin3e550_scale
 lin3e586_gain lin3e653_find lin3e38_lvl lin3e305_room.
Local Open Scope Z_scope.
Lemma all_constant k i : (6<=k)%nat -> kapT k i<=row_scale k i.
Proof.
 intro K. induction i as [|i IH];[exact (root_constant k K)|exact (next_constant k i ltac:(lia) IH)].
Qed.
End lin3i23_rows.

Module lin3w07_sharp.
Import lin3e309_factors.
Local Open Scope Z_scope.
Local Opaque root_power lin3e83_law.pK.
Lemma base_big k : (6<=k)%nat -> 2^9<=base_power k.
Proof.
 intro K. unfold base_power. apply Z.pow_le_mono_r;[lia|].
 pose proof (lin3e310_early.early_base k ltac:(lia)). lia.
Qed.
Local Open Scope nat_scope.
End lin3w07_sharp.

Module lin3f20_seed.
Import Individual62 lin3e9_unit lin3e38_sz lin3e38_lvl lin3e41_tow lin3e51_sweepv lin3e123_tg lin3e223_place lin3e227_upper lin3e257_measured
 lin3e504_hist lin3e573_order lin3e664_prefix lin3e669_origin lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e259_index lin3e717_cap
 lin3e717_gap lin3e717_paid lin3e715_saved lin3e696_last lin3e669_align lin3e653_find lin3e695_law lin3e671_law lin3e717_digits lin3f17_row
 lin3e93_sweep.
Local Opaque lin3e27_geo.lam2 rootDate valueAt lin3e659_bound.wideMarker.
Lemma unit_alone mg P f s a gs g y :
 (1<=mg)%Z -> 128<=P -> 64<=y -> y<=limit P -> endBounds P y g ->
 vtrain s gs=Some a -> rowAt mg P f y 2 a ->
 exists u,vobj s (OA gs g)=Some u /\
  margin mg (p4 P) (if f then KE else KV) 0 (3+y) 3 u.
Proof.
 intros R L Q U0 ([A B] & Rs) E H. unfold rowAt in *.
 destruct f;cbn [rowK rowH] in *.
 - destruct (bank_end mg (p4 P) K1 1 y a g KE 0 (3+y) R (small_cost P y L U0)
     (big_price _ L) Q ltac:(discriminate) H A B eq_refl) as (u & F & V).
   rewrite Rs in V. exists u. cbn [vobj]. rewrite E. exact (conj F V).
 - destruct (bank_end mg (p4 P) KE 0 y a g KV 0 (3+y) R (small_cost P y L U0)
     (big_price _ L) Q ltac:(discriminate) H A B eq_refl) as (u & F & V).
   rewrite Rs in V. exists u. cbn [vobj]. rewrite E. exact (conj F V).
Qed.
Lemma full_end k y :
 let C:=rootDate k in let d:=lowD k 3 in let r:=due k 0 in let j:=markerAt 2 C in
 let P:=upperP k in let x:=valueAt d r C j in
 6<=k -> ~rootFirst k C -> rootFull k C -> y<=limit P ->
 endBounds P y (Z.to_N (x-tollL P)).
Proof.
 intros C d r j P x K NF Y U.
 destruct (full_last k C K Y) as [X|[_ E]];[contradiction|]. fold j in E.
 unfold rootFull in Y. fold C d r j x P in Y. change (tollL P<=x)%Z in Y.
 pose proof (proj1 (bottom_ready k K)) as V. change (viable d r) in V.
 pose proof (proj1 (room_digits k C ((C+1)/2) K (le_n _) (le_n _))) as Age.
 unfold clearanceExp in Age.
 assert (Ej:j=(C+1)/2) by (unfold j,markerAt;lia).
 assert (J1:1<=(C+1)/2) by (apply Nat.div_le_lower_bound;lia).
 pose proof (root_clearance k C j y K (le_n _) ltac:(lia) U) as D.
 fold C d r x P in D. pose proof (BQ_ge y).
 apply end_form.
 - destruct (boundary_spec (fun i=>(valueAt d r C i<=?AP (dP d))%Z) j) as (_ & _ & S3).
   change (boundary_at (fun i=>(valueAt d r C i<=?AP (dP d))%Z) j) with (rootLen k C) in S3.
   rewrite E in S3. pose proof (proj1 (Z.leb_le _ _) (S3 (j-1) ltac:(lia))) as Bd.
   pose proof (floor_root k (C-1) (j-1) K ltac:(lia)) as Fl. fold d r in Fl.
   pose proof (mark_across d r C (j-1) (proj1 V) ltac:(lia)) as Ma.
   replace (S (j-1)) with j in Ma by lia. fold x in Ma.
   change (valueAt d r C (j-1)<=AP P)%Z in Bd.
   pose proof (regPL k 1 ltac:(lia)) as L. change (RegSz P) in L.
   rewrite (AP_R _ L) in Bd. pose proof (L_A P L). unfold tollL.
   rewrite (UK_R P L),p4_eq. split;[unfold tollL in D,Y;rewrite (UK_R P L) in D,Y;lia|lia].
 - pose proof (marker_digit k C j K ltac:(lia)) as Dg. fold d r x in Dg.
   pose proof (toll_digit k K) as F. fold P in F. lia.
Qed.
End lin3f20_seed.

Module lin3w02_s16gen.
Import lin3e27_geo lin3e83_law lin3e699_guard lin3e699_pin lin3e787_stop lin3e547_amount.
Local Open Scope Z_scope.
Local Opaque lin3e137_cnt.cntA lin3e696_room.lastRoom Yq pK lin3e35_kap.P0K lastTurn Z.pow.
Lemma lam2_num : lam2=68317413376.
Proof. vm_compute. reflexivity. Qed.
Lemma measured_pos k q : 0<lin3e699_pin.measured k q.
Proof.
 unfold lin3e699_pin.measured. apply Z.mul_pos_pos.
 - refine (Z.lt_le_trans _ _ _ _ (proj1 (firstY k))). apply Z.pow_pos_nonneg;lia.
 - apply Z.pow_pos_nonneg;[rewrite lam2_num;reflexivity|lia].
Qed.
Lemma charge_measured k q : charge k q=160*1021*256*1021*lin3e699_pin.measured k q.
Proof. unfold charge,lin3e699_pin.measured. reflexivity. Qed.
End lin3w02_s16gen.

Module lin3w13_rootg.
Import lin3e659_bound lin3e699_pin lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured
 lin3e504_hist lin3e546_gate lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law
 lin3e548_cut lin3i04_start lin3i20_start lin3e550_scale lin3e547_product lin3e309_factors lin3e305_room lin3e504_band lin3e92_inv lin3e38_fin.
Local Open Scope Z_scope.
Local Transparent base_power pK root_power.
Lemma start_form k : startMass k=68317413375*due k 0%nat+kap2K k. Proof. reflexivity. Qed.
Lemma limit_form k : limitMass k=68317413375*M2K k+kap2K k. Proof. reflexivity. Qed.
Lemma m2_form k : M2K k=(4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4. Proof. reflexivity. Qed.
Lemma rp_form k : root_power k=4^Z.of_nat (upperP k). Proof. reflexivity. Qed.
Lemma bp_form k : base_power k=2^pK k. Proof. reflexivity. Qed.
Lemma cap_form k y : vL lam2 (kap2K k) y=68317413375*y+kap2K k. Proof. reflexivity. Qed.
Lemma cap_row k y : capital (lowD k 3) y=68317413375*y+kap2K k. Proof. reflexivity. Qed.
Lemma lam_row k : dlam (lowD k 3)=lam2. Proof. reflexivity. Qed.
Lemma dp_row k : dP (lowD k 3)=upperP k. Proof. reflexivity. Qed.
Lemma mass_row k : capital (lowD k 3) (due k 0%nat)=startMass k. Proof. rewrite cap_row,start_form. reflexivity. Qed.
Lemma due_nn k : (6<=k)%nat -> 0<=due k 0%nat.
Proof. intro K. pose proof (proj1 (due_band k 0 ltac:(lia) ltac:(lia))). unfold lo2K in *. lia. Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e573_land.hitAt lin3e580_sound.allGate lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund
 lin3e270_range.span lin3e584_row.profile.
Lemma kap_nn k : (6<=k)%nat -> 0<=kap2K k.
Proof. intro K. exact (kap_all k 0 ltac:(lia)). Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e573_land.hitAt lin3e580_sound.allGate lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund
 lin3e270_range.span lin3e584_row.profile.
Lemma reg_row k : (6<=k)%nat -> RegSz (upperP k).
Proof. intro K. exact (regPL k 1 ltac:(lia)). Qed.
Lemma yq_pos k : (6<=k)%nat -> 0<Yq k 20 5.
Proof. intro K. apply lin3e92_inv.Yq_pos;first [exact K|unfold expOK;lia|lia]. Qed.
Local Opaque startMass limitMass root_power base_power kap2K pK AP N1 N2 cL20 M2K lin3h15_e504_hist.due upperP vL capital lowD.
Lemma first_gain : increase 1=273269653501. Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma kap_tiny k : (6<=k)%nat -> 273269653501*kap2K k<=limitMass k.
Proof.
 intro K. pose proof (proj1 (full_limit k 1) (safe_small k 1 ltac:(lia) ltac:(lia))) as X.
 rewrite first_gain in X.
 rewrite start_form in X. pose proof (due_nn k K). pose proof (kap_nn k K). lia.
Qed.
Lemma limit_low k : (6<=k)%nat -> 30*limitMass k<=vL lam2 (kap2K k) (AP (upperP k)).
Proof.
 intro K. pose proof (kap_tiny k K) as A. rewrite limit_form in A |- *.
 pose proof (kap_nn k K) as B.
 pose proof (reg_row k K) as R.
 rewrite cap_form,(lin3h78_wide.ap_form _ R). pose proof (lin3e38_sz.A_big _ R) as Big. pose proof (Nat2Z.is_nonneg (upperP k)) as Na.
 rewrite m2_form in *.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D.
 revert A B D Big Na. generalize ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)) (kap2K k) (Z.of_nat (upperP k)).
 clear. intros. lia.
Qed.
Theorem under_mass k G : (6<=k)%nat -> 64<=pK k -> 0<=G -> (G+29)*Yq k 20 5*N1<=30*(N2*base_power k) ->
 G*startMass k<=vL lam2 (kap2K k) (AP (upperP k)).
Proof.
 intros K P N H. pose proof (Z.div_mod (G+29) 30 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (G+29) 30 ltac:(lia)) as M.
 set (I:=(G+29)/30) in *. assert (I0:0<=I) by lia. assert (GI:G<=30*I) by lia.
 assert (YN:0<=Yq k 20 5*N1).
 { apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ (yq_pos k K))|vm_compute;discriminate]. }
 assert (T:I*Yq k 20 5*N1<=N2*base_power k).
 { apply (proj2 (Z.mul_le_mono_pos_l _ _ 30 ltac:(lia))). refine (Z.le_trans _ _ _ _ H).
   replace (30*(I*Yq k 20 5*N1)) with (30*I*(Yq k 20 5*N1)) by ring. replace ((G+29)*Yq k 20 5*N1) with ((G+29)*(Yq k 20 5*N1)) by ring.
   apply Z.mul_le_mono_nonneg_r;[exact YN|lia]. }
 pose proof (sharp_limit k I ltac:(lia) P I0 T) as S. pose proof (limit_low k K) as L.
 assert (S0:0<=startMass k).
 { rewrite start_form. pose proof (due_nn k K). pose proof (kap_nn k K). lia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ S0 GI) as Q. lia.
Qed.
Theorem under_ap k C m : (6<=k)%nat -> 64<=pK k -> (m<=C)%nat ->
 (gainAt lam2 C m+29)*Yq k 20 5*N1<=30*(N2*base_power k) -> valueAt (lowD k 3) (due k 0%nat) C m<=AP (upperP k).
Proof.
 intros K P J H. destruct (bottom_ready k K) as [V R]. destruct V as (D & _).
 assert (G0:0<=gainAt lam2 C m).
 { unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;vm_compute;discriminate. }
 pose proof (under_mass k _ K P G0 H) as M. rewrite cap_form in M.
 pose proof (mass_mark (lowD k 3) (due k 0%nat) C m D J) as E. rewrite cap_row,mass_row,lam_row in E. rewrite <-E in M.
 clear - M. lia.
Qed.
Theorem date_between k C : (6<=k)%nat -> rootLimit k C -> ~rootLimit k (S C) -> rootDate k=S C.
Proof.
 intros K A B. pose proof (at_cut k _ C ltac:(lia) (root_date k K)) as L. pose proof (at_cut k _ (S C) ltac:(lia) (root_date k K)) as H.
 pose proof (proj1 L A) as P. assert (J:~(S C<rootDate k)%nat) by (intro W;exact (B (proj2 H W))). lia.
Qed.
Lemma n1_val : N1=3590004782356843500355785734662321680034230697984. Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma n2_val : N2=307673983997509946572800000. Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
Lemma band_const x w y : 0<=y -> 1000<=x -> 28*(1021*256*1021*(y*(lam2*x)))<w -> (x+29)*y*N1<=30*(N2*w).
Proof.
 intros Y X A. rewrite n1_val,n2_val. unfold lam2 in *. pose proof (Z.mul_le_mono_nonneg_l _ _ _ Y X) as E.
 replace (y*(68317413376*x)) with (68317413376*(y*x)) in A by ring. replace ((x+29)*y) with (y*x+29*y) by ring.
 revert A E Y. generalize (y*x). clear. intros. lia.
Qed.
End lin3w13_rootg.

Module lin3w23_marker.
Import lin3e659_bound lin3e699_pin lin3e27_geo lin3e83_law lin3e257_measured lin3e504_hist lin3e555_order lin3e699_guard lin3e699_bound lin3e696_room
 lin3e671_law.
Local Open Scope Z_scope.
Local Transparent lin3e309_factors.base_power pK lin3e309_factors.root_power.
Theorem last_marker k : (6<=k)%nat -> 64<=pK k -> (0<wideMarker (lowD k 3) (due k 0%nat) (lastTurn k))%nat.
Proof.
 intros K P. destruct (turn_spec k K) as (T & _ & All). pose proof (room_past k _ K (root_date k K)) as Rm.
 destruct (lastTurn k) as [|p] eqn:E;[exfalso;lia|].
 pose proof (All p (Nat.lt_succ_diag_r p)) as A. unfold turnsOK in A. apply Z.ltb_lt in A. rewrite lin3w02_s16gen.charge_measured in A.
 apply lin3f68_mark.marker_pos;[apply Nat.div_str_pos;lia|].
 rewrite lin3w13_rootg.dp_row. apply lin3w13_rootg.under_ap;[exact K|exact P|lia|].
 unfold gainAt. rewrite Nat.sub_0_r. change (muL lam2^Z.of_nat 0) with 1. rewrite Z.mul_1_l.
 unfold measured in A. replace (Z.of_nat (p+2)) with (Z.succ (Z.of_nat (S p))) in A by lia.
 rewrite Z.pow_succ_r in A by lia.
 pose proof (lin3w13_rootg.yq_pos k K) as Y.
 assert (X:1000<=lam2^Z.of_nat (S p)).
 { rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (0<lam2^Z.of_nat p) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
   change lam2 with 68317413376 at 1. lia. }
 rewrite lin3w13_rootg.bp_form. apply lin3w13_rootg.band_const;[lia|exact X|].
 assert (N:0<=Yq k 20 5*(lam2*lam2^Z.of_nat (S p))) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|lia]]).
 revert A N. generalize (Yq k 20 5*(lam2*lam2^Z.of_nat (S p))) (2^pK k). clear. intros. lia.
Qed.
End lin3w23_marker.

Module lin3i40_inst.
Import Znumtheory Zpow_facts lin3e221_loop lin3e41_tow lin3h30_ladder lin3e549_gate lin3e39_inst lin3e302_pure lin3h17_e546_gate lin3h22_values
 lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3h32_line lin3h36_four lin3i27_grow lin3i31_tower.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation childClock := lin3e570_ready.childClock.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT lin3h22_values.amountAt.
Lemma rect_kc k a b c a' b' c' W (x:nat->Z) U K : rowRect (d3K k a b c) W x U K -> rowRect (d3K k a' b' c') W x U K.
Proof. intro R. exact R. Qed.
Lemma rect_low3 n a b c W U K :
 rowRect (e4 (level n) 0) W (childClock (d3K (level n) 17 17 0) (am (level n) 0)) U K ->
 rowRect (dscG (level n) 0) W
  (childClock (lin3i27_grow.lowD (d3K (level n) a b c) (dscG (level n)) 0) (lin3i27_grow.lowR n (d3K (level n) a b c) (dscG (level n)) 0)) U K.
Proof. intro R. cbn [lin3i27_grow.lowD lin3i27_grow.lowR]. exact R. Qed.
End lin3i40_inst.

Module lin3w09_lean.
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e42_fast lin3e551_read lin3e565_seed lin3e566_core lin3e570_ready lin3e525_tick
 lin3e569_track lin3e570_row lin3e570_chain lin3e583_pass lin3e583_block lin3e594_prefix lin3e664_prefix lin3e665_align lin3e672_lean lin3e659_bound
 lin3e695_turn lin3e570_quiet lin3e549_fee lin3e566_stream lin3e566_weight lin3e570_block lin3e570_slots lin3e582_route lin3e768_pass lin3e774_inside
 lin3e774_pass lin3e230_cost.
Local Opaque lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill toRow lin3e223_place.bigToken.
Local Strategy -100 [rowSend].
Local Notation rapid := lin3e318_three.rapid.
Definition leanRoute d r j := let t:=localDate j in let u:=t+3 in
 (forall v,t<=v<u -> rowFund d r v) /\ viable d r /\ rapid d /\ durable d r u /\ markedFrom d r u /\
 trainPrice d (rowPrice d r u) /\ (rowPrice d r u<lin3e227_upper.tollL (dP d))%Z /\ route (dP d) (rowPrice d r u) (feeAt d r t).
Lemma lean_prices d r h : leanRoute d r h -> payable4 d (rowCore d r h).
Proof.
 intros (F & V & _ & _ & _ & X & _). pose proof (proj1 V) as D.
 destruct (row_diagonal d r h (proj1 (proj2 D))) as (B & C & E & G).
 unfold payable4. cbv zeta. rewrite <-B,<-C,<-E,<-G.
 exact (conj (proj1 (price_bounds d r (localDate h) (F (localDate h) ltac:(lia))))
   (conj (price_bounds d r (S (localDate h)) (F (S (localDate h)) ltac:(lia)))
   (conj (proj1 (price_bounds d r (S (S (localDate h))) (F (S (S (localDate h))) ltac:(lia)))) (proj1 X)))).
Qed.
Lemma lean_ready d r h :
 RegA (dP d) -> routePaid d r h -> leanRoute d r (S h) -> rowReady d r h.
Proof.
 intros R A B. pose proof (route_lv _ _ _ A) as D.
 split;[exact D|]. split;[exact R|]. split;[exact (route_prices _ _ _ A)|].
 rewrite <-step_core by exact (proj1 (proj2 D)).
 exact (conj (lean_prices _ _ _ B) (route_rich _ _ _ R A)).
Qed.
Lemma lean_sent d r h :
 RegA (dP d) -> (forall i,i<=h -> routePaid d r i) -> leanRoute d r (S h) ->
 sentAt d r (localDate (S h)) (rowGap d r h)=childClock d r h.
Proof.
 intros R A Z0. rewrite sent_gap by exact (proj1 (proj2 (route_lv _ _ _ (A h ltac:(lia))))).
 apply stream_law. intros i I. destruct (Nat.eq_dec i h) as [->|N].
 - exact (lean_ready _ _ _ R (A h (le_n _)) Z0).
 - exact (route_ready _ _ _ R (A i I) (A (S i) ltac:(lia))).
Qed.
Lemma lean_room d r h :
 RegA (dP d) -> routePaid d r h -> leanRoute d r (S h) ->
 (0<=thirdGap (dP d) (savedAt d r (localDate (S h)) (rowGap d r h)))%Z.
Proof.
 intros R A (F & _). apply lin3e288_reserve.rich_gap;[exact R|exact (route_rich _ _ _ R A)| |].
 - exact (proj1 (price_bounds d r (localDate (S h)) (F (localDate (S h)) ltac:(lia)))).
 - pose proof (proj2 (price_bounds d r (S (localDate (S h))) (F (S (localDate (S h))) ltac:(lia)))).
   pose proof (lin3e288_class.max_width _ (route_lv _ _ _ A)). lia.
Qed.
Lemma lean_present d r u g v :
 u mod 2=0 -> RegA (dP d) -> viable d r -> rapid d -> (rowPrice d r u<lin3e227_upper.tollL (dP d))%Z ->
 (0<=rowPrice d r u)%Z -> route (dP d) (rowPrice d r u) g ->
 let w:=(passGaps d r (S u) (u/2)++[backGap (dP d) (rowPrice d r u) g],None,None)::v in
 present d r (S u) w /\ visible w=(S u/2,backGap (dP d) (rowPrice d r u) g,None,None).
Proof.
 intros Ev R V Rap Low Pos (_ & U & _) w.
 pose proof (Nat.div_mod u 2 ltac:(clear;lia)) as Du. rewrite Ev in Du.
 assert (E2:S u/2=u/2) by (symmetry;apply (Nat.div_unique (S u) 2 (u/2) 1);clear - Du;lia).
 set (rs:=lin3e594_prefix.saved d r (S u) (u/2)).
 assert (Len:length rs=u/2) by (unfold rs,lin3e594_prefix.saved,lin3e530_ledger.ledger;rewrite length_map,length_seq;reflexivity).
 assert (Ew:w=lvOf (dP d) (rs,backGap (dP d) (rowPrice d r u) g,None,None)::v) by reflexivity.
 assert (So:lin3e544_head.solid (dP d) rs).
 { destruct (lin3e664_prefix.usable d r u V) as (M & Good & _).
   destruct (lt_dec (wideMarker d r u) (u/2)) as [J|J].
   - pose proof (proj1 (lin3e695_edge.first_iff d r u V Rap) (or_introl J)) as B. exfalso. clear - B Low. lia.
   - assert (Q:u/2=wideMarker d r u) by (clear - M J;lia). unfold rs. rewrite Q. exact Good. }
 assert (Vw:visible w=(u/2,backGap (dP d) (rowPrice d r u) g,None,None)) by (rewrite Ew,visible_row,Len;reflexivity).
 split;[|rewrite E2;exact Vw]. split;[split|].
 - exists rs,(backGap (dP d) (rowPrice d r u) g),(@None N),(@None N),v.
   split;[exact Ew|]. split;[exact So|]. split;[rewrite Len;reflexivity|]. rewrite Len. cbn [lin3e552_start.spare].
   clear - Du. lia.
 - unfold exactCount. rewrite Vw. cbn [lin3e552_start.spare]. clear - Du. lia.
 - rewrite Ew. apply lin3e558_quiet.give_stock.
   pose proof (lin3e274_return.return_reserve (dP d) (dM d) (rowPrice d r u) g R (lin3e288_class.max_width d (proj1 V)) Pos U) as [A B].
   unfold backGap. change (B0of (dP d) (dM d)<=Z.of_N (Z.to_N (lin3e257_div.token (dP d) (rowPrice d r u) g)-2))%Z. lia.
Qed.
Theorem lean_parent d r h z Rt Tail t v :
 RegA (dP d) -> (forall l,l<=h -> routePaid d r l) -> leanRoute d r (S h) -> overRow d r h z t ->
 walks (Pnx (dP d)) (childClock d r h) t Rt v Tail ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 false 0 z false 0 s /\
   walks (dP d) (rowIn d r (thirdDate h+3)) s Rt w Tail /\
   overRow d r (S h) w v.
Proof.
 intros R Pay Lean T V. unfold overRow in T |- *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(lean_sent d r h R Pay Lean) in V.
 pose proof (lean_room d r h R (Pay h (le_n _)) Lean) as Room.
 destruct Lean as (F & Vi & Rap & Du & Mk & X & Low & Ro).
 destruct T as (A & E & Et).
 assert (M4:localDate (S h) mod 4=1) by (unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia).
 set (h0:=localDate (S h)) in *.
 destruct (row_three d r h0 _ z false 0 F A E) as (s & W & J & Y & D).
 rewrite (row_slots d r h0 _ M4) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,Et in Z0.
 assert (C:(4100<=feeAt d r h0)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply lin3e558_quiet.read_stock in O. exact (proj2 O). }
 unfold sentAt in V.
 assert (V':walks (Pnx (dP d)) (further (dP d) (rowPrice d r (h0+3)) (feeAt d r h0) (savedAt d r h0 (rowGap d r h))) []
   (runsZ (Pnx (dP d)) t Rt) v Tail) by exact V.
 pose proof (train_parent d r (h0+3) s _ _ _ v Tail Vi Du Mk J X C (proj2 (proj2 Ro)) Room V') as Act.
 assert (Ev:(h0+3) mod 2=0).
 { pose proof (Nat.div_mod h0 4 ltac:(lia)) as Q. rewrite M4 in Q. symmetry. apply (Nat.mod_unique _ 2 (2*(h0/4)+2));lia. }
 destruct (lean_present d r (h0+3) (feeAt d r h0) v Ev R Vi Rap Low (proj1 X) Ro) as [Pw Vw].
 exists s. eexists. split;[exact (route_include _ _ _ _ _ _ _ _ _ _ W)|].
 split;[rewrite Z0;exact Act|].
 replace (h0+4) with (S (h0+3)) by lia. split;[exact Pw|]. split;[|reflexivity].
 rewrite Vw. f_equal. f_equal. f_equal.
 rewrite <-kept_gap by exact (proj1 (proj2 (proj1 Vi))). reflexivity.
Qed.
End lin3w09_lean.

Module lin3w09_cut.
Import Individual62 lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_ready lin3e570_row lin3e570_chain
 lin3e583_pass lin3e583_block lin3e664_prefix lin3e665_align lin3e672_lean lin3e674_lift lin3e675_zero lin3e659_bound lin3e716_rear lin3e716_iter
 lin3e729_slots lin3f27_fold lin3e663_drift lin3e695_drop lin3e695_turn.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation rapid := lin3e318_three.rapid.
Local Notation leanRoute := lin3w09_lean.leanRoute.
Definition routesTo d r h := (forall j,j<h -> routePaid d r j) /\ (routePaid d r h \/ leanRoute d r h).
Lemma routes_paid d r h : (forall j,j<=h -> routePaid d r j) -> routesTo d r h.
Proof. intro A. split;[intros j J;apply A;lia|left;exact (A h (le_n _))]. Qed.
Theorem over_visitsL A d r m M : RegA (dP d) -> thirdDate M<=m -> routesTo d r M ->
 visitsV (dP d) (rowIn d r) m A -> visitsV (Pnx (dP d)) (childClock d r) M (overV A d r).
Proof.
 intros Rg HM [Pay Last] (F & Flat & Walk).
 apply lin3i36_visit.walking_visits;[exact (lin3i36_visit.flexible_over A d r F)|].
 intros R j t c v Tail Hj (z & O & Start) Run.
 assert (Step:exists s w,routeActions (dP d) (rowIn d r) (thirdDate j) 3 false 0 z false 0 s /\
   walks (dP d) (rowIn d r (thirdDate j+3)) s R w Tail /\ overRow d r (S j) w v).
 { destruct (Nat.eq_dec (S j) M) as [E|N].
   - subst M. destruct Last as [P|L].
     + refine (walking_parent d r j z R Tail t v Rg _ O Run). intros l Hl.
       destruct (Nat.eq_dec l (S j)) as [->|N];[exact P|exact (Pay l ltac:(lia))].
     + exact (lin3w09_lean.lean_parent d r j z R Tail t v Rg (fun l Hl=>Pay l ltac:(lia)) L O Run).
   - exact (walking_parent d r j z R Tail t v Rg (fun l Hl=>Pay l ltac:(lia)) O Run). }
 destruct Step as (s & w & Path & Step & O').
 pose proof (lin3i36_visit.third_add (S j) (M-S j)) as E2. replace (S j+(M-S j)) with M in E2 by lia.
 assert (E1:thirdDate (S j)=S (thirdDate j+3)) by (unfold thirdDate;lia).
 destruct (Flat R (thirdDate j) z c 3 false 0 s ltac:(lia) ltac:(lia) Start Path) as (mid & Move & Next).
 destruct (Walk R (thirdDate j+3) s mid w Tail ltac:(lia) Next Step) as (dst & Back & Done).
 exists dst. split;[exact (progress_trans _ _ _ _ Move Back)|].
 exists w. split;[exact O'|]. rewrite E1. exact Done.
Qed.
Inductive cutsL : nat -> (nat->Z) -> list (ldat*Z) -> nat -> nat -> nat -> list rowD -> Prop :=
| cl_nil P g h mA : h<=mA -> cutsL P g [] h h mA []
| cl_cons P g d r l h h1 m mA i q ws :
   P=dP d -> (forall u,u<mA -> g u=rowIn d r u) -> RegA (dP d) -> routesTo d r h1 ->
   cutsL (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
   q<=3 -> (forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v) ->
   viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r (thirdDate h1+q) ->
   thirdDate h1+q<m -> m<=mA ->
   fitsRow d r (thirdDate h1+q) ((thirdDate h1+q)/2) -> forced d r (thirdDate h1+q) -> markedFrom d r (thirdDate h1+q) ->
   cutsL P g ((d,r)::l) h m mA ((d,r,thirdDate h1+q,m,lin3i38_kept.cutFields d r h1 q)::ws).
Theorem cascadeL l : forall P g h m mA ws A R t c,
 cutsL P g l h m mA ws -> visitsV P g mA A -> stackV A l R h t c ->
 exists T post dst,c -[tm]->* dst /\ A T m post dst /\
  runsZ P post T=rowsRuns ws (runsZ (lin3i38_kept.topP P l) t R).
Proof.
 induction l as [|[d r] l IH];intros P g h m mA ws A R t c C V S0.
 - inversion C;subst. cbn [lin3i36_visit.stackV] in S0. exists R,t,c. split;[constructor|]. split;[exact S0|reflexivity].
 - inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Du Hu Hm Fit Fo Mk];subst.
   cbn [lin3i36_visit.stackV] in S0.
   pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
   pose proof (over_visitsL A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
   destruct (IH _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
   destruct (lin3i38_kept.cut_rowK A d r i m h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu Vi L Ra Li Du Hu Fit Fo Mk O1)
     as (T & post & dst & Run2 & End & Kp).
   exists T,post,dst. split;[exact (evstep_trans _ _ _ _ Run1 (progress_evstep _ _ _ Run2))|]. split;[exact End|].
   cbn [rowsRuns lin3i38_kept.topP]. rewrite <-W1.
   apply (lin3i38_kept.kept_word d r (thirdDate h1+q) m _ T post _ _ (Nat.lt_le_incl _ _ Hu) Kp).
   destruct (m-(thirdDate h1+q)) as [|j] eqn:Ej;[exfalso;lia|]. cbn [savedCount]. f_equal. lia.
Qed.
Theorem cascade_bottomL d r l P g h m mA ws A R t c :
 cutsL P g ((d,r)::l) h m mA ws -> visitsV P g mA A -> stackV A ((d,r)::l) R h t c ->
 exists u fv ws' T post dst,ws=(d,r,u,m,fv)::ws' /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (rowsRuns ws' (runsZ (lin3i38_kept.topP P ((d,r)::l)) t R)))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Proof.
 intros C V S0.
 inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Du Hu Hm Fit Fo Mk];subst.
 cbn [lin3i36_visit.stackV] in S0.
 pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (over_visitsL A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
 destruct (cascadeL l _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (lin3i38_kept.cut_rowK A d r i m h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu Vi L Ra Li Du Hu Fit Fo Mk O1)
   as (T & post & dst & Run2 & End & Kp).
 exists (thirdDate h1+q),(lin3i38_kept.cutFields d r h1 q),ws0,T,post,dst. split;[reflexivity|]. split;[exact Hu|].
 split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[cbn [lin3i38_kept.topP];rewrite <-W1;exact Kp|].
 split;[reflexivity|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
 exact (keep_later d r (thirdDate h1+q) _ i Vi L Ra Du (Nat.Div0.div_le_upper_bound (thirdDate h1+q) 2 (thirdDate h1+q) ltac:(clear;lia)) Fit Fo Mk).
Qed.
End lin3w09_cut.

Module lin3w09_rect.
Import Individual62 lin3e20_zone lin3e39_inst lin3e41_tow lin3e565_seed lin3e566_core lin3e570_ready lin3e570_row lin3e695_drop lin3e695_turn
 lin3e570_block lin3e570_slots lin3e582_route lin3e774_inside lin3e38_sz.
Local Notation X4 P := (4^Z.of_nat P)%Z.
Lemma four_big n : 10<=n -> (100*Z.of_nat n<=X4 n)%Z.
Proof.
 intro H. induction H as [|n H IH];[vm_compute;discriminate|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
End lin3w09_rect.

Module lin3h94_cross.
Import lin3e93_sweep lin3e96_ind lin3h05_origin lin3e223_cycle lin3e368_origin lin3e221_place lin3e221_loop lin3e223_place lin3e223_token
 lin3e224_rear lin3e227_relay.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Definition crossAt (o:bool) n Fb Q (out:side) dst :=
 let ka:=level n in let k:=pairsO o Q in
 let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 let j:=nextEight b in let d:=twoExtra u in
 gates ka b u /\ exists s m,carryData ka b u s m /\
 let w:=lowerGap ka j d (bigToken s m) in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 slot n o (S k) (S d) (Placed w) (Lres (S n) Fb) out dst.
End lin3h94_cross.

Module lin3v20_cross2.
Import lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc lin3h05_origin lin3h07_shift lin3e787_first lin3e221_loop lin3e227_relay
 lin3h94_cross lin3e221_blocks lin3e137_cnt lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin.
Local Opaque lin3e525_bridge.freeAt lin3e223_place.upperP freeAtO.
Theorem cross_shift o n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 first_dateO o ka<=Q -> 2*pairsO o (S Q)<=cntA (S n) o ->
 fitsK ka (pairBase ka o k+10) -> enables ka j d ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists dst,c -[tm]->+ dst /\ lin3h94_cross.crossAt o n Fb Q (den Rr 0inf) dst.
Proof.
 intros ka k j d L Count F En (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 rewrite Nk in Count. fold k in Count.
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;lia) Count F (le_n _) A En C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 exists mid. split.
 - unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by lia.
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
   exact Move.
 - unfold lin3h94_cross.crossAt. fold ka. split;[exact A|]. exists s,x. split;[exact C|].
   cbv zeta. fold j d k. split;[exact Bound|exact Placed].
Qed.
End lin3v20_cross2.

Module lin3x03_ltwo.
Import lin3e83_law Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e35_kap lin3e36_resK lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Opaque balanceAt.
Definition frTwo (u:nat) : lin3f27_link.front := if Nat.even u then lin3f27_link.FE else lin3f27_link.FV.
Section Two.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S kk)).
Definition qeTwo : nat := 2*PK ka+6+u2*(PK ka+3)+S dd.
End Two.
End lin3x03_ltwo.

Module lin3xf2_cut.
(* a row that the stop finds exactly at its deadline: no paid visit *)
Import Individual62 lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e565_seed lin3e570_ready lin3e570_row lin3e570_chain
 lin3e583_pass lin3e583_block lin3e664_prefix lin3e665_align lin3e672_lean lin3e674_lift lin3e675_zero lin3e659_bound lin3f27_link lin3e716_rear
 lin3e716_iter lin3e729_slots lin3f27_fold lin3e663_drift lin3e695_drop lin3e695_turn.
Local Notation cutFields := lin3i38_kept.cutFields.
Theorem tie_rowK A d r h q R t c :
 let u:=thirdDate h+q in
 visitsV (dP d) (rowIn d r) u A ->
 q<=3 -> (forall v,thirdDate h<=v<u -> rowFund d r v) ->
 overV A d r R h t c ->
 exists T post dst,c -[tm]->* dst /\ A T u post dst /\
  runsZ (dP d) post T=rowRuns d r u u (cutFields d r h q) (runsZ (Pnx (dP d)) t R).
Proof.
 intros u V Hq Fu (z & O & Start).
 destruct O as (Pz & Ez & Et).
 destruct (lin3i38_kept.risesK d r (thirdDate h) _ z q false 0 Hq Fu Pz Ez) as (w & Act & Pw & Tw & Vw).
 fold u in Act,Pw.
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R u w c1).
 { destruct q as [|q].
   - destruct Act as (_ & _ & <-). exists c. split;[constructor|].
     unfold u. rewrite Nat.add_0_r. exact Start.
   - destruct (proj1 (proj2 V) R (thirdDate h) z c (S q) false 0 w ltac:(fold u;lia) ltac:(lia) Start Act) as (c1 & Run & Next).
     exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Next]. }
 destruct Mid as (c1 & Run1 & Start1).
 exists R,w,c1. split;[exact Run1|]. split;[exact Start1|].
 pose proof (lin3i38_kept.present_kept d r u w R Pw) as Kp. rewrite Vw,Tw,Et in Kp.
 apply (lin3i38_kept.kept_word d r u u (u/2) R w _ _ (le_n _)).
 - rewrite Nat.sub_diag. exact Kp.
 - rewrite Nat.sub_diag. reflexivity.
Qed.
End lin3xf2_cut.
