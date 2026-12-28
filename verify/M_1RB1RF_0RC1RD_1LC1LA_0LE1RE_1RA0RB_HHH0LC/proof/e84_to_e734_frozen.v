(* 51 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen c6_to_z09_h2 d0_to_e18_cycle d18_to_d26_hand d27_to_s14_ffast e0_to_e0_fastphi e107_to_e472_return
 e111_conv_to_int e112_to_e216_room e126_to_e133_vlife e126_to_e402_gate e12_to_e12_place e131_to_f79_base e133_to_e240_wake e134_to_i06_rear
 e136_to_e608_balance e137_to_e293_walk e138_to_e612_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e206_to_e618_low e210_to_e690_price
 e21_to_e196_balance e225_to_e226_exit e237_to_xx0_contact e25_to_e67_next e331_to_e709_stage e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti
 e38_to_e239_charge e478_to_e478_gen e50_to_e87_run e51_to_e107_sweep e51_to_z07_low e52_to_e52_e2 e53_to_e231_rear e54_to_e90_res e56_to_e84_odd
 e63_to_e72_lev e74_to_e96_ind e77_to_e98_inst e83_to_e105_model e89_to_e701_range e93_to_e191_boundary e94_to_e109_gh e98_frz0_to_wake e98_to_e106_ev
 r2_to_r6_sym r_to_t_count.
From L3 Require lin3e476_step.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e401_first.
Import List lin3e82_word lin3e116_abs lin3e213_train lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition priceV p := 2*p4 (S p)-2.
Definition branchK I := if Nat.eqb (bres I) 1 then K1 else KE.
Definition branchH I := if Nat.eqb (bres I) 1 then [] else [0%nat].
Definition firstV q p I :=
 let H:=priceV (S p) in
 match bres I with
 | O => 4*I+4-H
 | 1%nat => (-I+3+p4 (S q))/2-H
 | 2%nat => I-14-H
 | _ => I-17-H
 end.
Definition pairV q p I :=
 let J:=firstV q p I in
 (if Nat.eqb (bres I) 0 then J-14 else 4*J+4)-priceV p.
Definition enoughV q p I :=
 4*(mqZ (Z.of_nat q)+1)+64*Z.of_nat q+100<=p4 p /\
 8*p4 (S (S p))<=I /\ I+8*p4 (S (S p))<=p4 (S q).
Definition oneV q p I : sst :=
 match bres I with
 | O => (KV,[0%nat],S q,firstV q p I)
 | 1%nat => (K1,[],q,firstV q p I)
 | _ => (KE,[0%nat],q,firstV q p I)
 end.
Definition twoV q p I : sst := (branchK I,branchH I,S q,pairV q p I).
Lemma first_marker q p I : enoughV q p I ->
 vmk (KV,[0%nat],q,I) (6*lin3e0_fastphi.LpF (S p))%N=Some (oneV q p I).
Proof.
 intros (Budget & Low & High).
 assert (N:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 unfold vmk,oneV,firstV,priceV. cbv zeta. unfold lval. cbn [hv]. rewrite sixLz,<-p4_eq.
 rewrite !fourS in *.
 destruct (bres I) as [|[|[|b]]];cbv zeta;
 repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end;reflexivity.
Qed.
End lin3e401_first.

Module lin3e401_scale.
Import List lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e214_end lin3e213_train lin3e401_first lin3e216_room lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition far_scale z p :=
 10<=p /\ z<=3*p /\ p+6<=z.
Theorem enough_train q e I b p :
 let x:=e-2 in let z:=sizeD q x in
 scales3 q x -> lin3e233_middle.middle q I ->
 far_scale z p -> (Z.of_nat b<=p4 (z3 q x))%Z ->
 enoughV z p (valueD x I-Z.of_nat b).
Proof.
 intros x z Scale M (P & U & L) B.
 pose proof (train3_range _ _ _ Scale M) as (_ & Low & High).
 pose proof (scale_square p P) as Price.
 assert (Y:p4 (S z)=(256*p4 (z3 q x))%Z).
 { unfold z,sizeD. change (p4 (S (S (S (S (z3 q x)))))=(256*p4 (z3 q x))%Z).
   rewrite !fourS. ring. }
 assert (W:S (S (S p))<=z3 q x) by (unfold z,sizeD in L;lia).
 pose proof (compare_p4 _ _ W) as D. rewrite !fourS in D.
 unfold enoughV. split.
 - unfold mqZ. clear - P Price U x z;nia.
 - rewrite Y. unfold valueD. rewrite !fourS. clear - B Low High Price D;nia.
Qed.
End lin3e401_scale.

Module lin3e394_odd.
Import List lin3e203_ret lin3e359_return lin3e233_middle lin3e213_contact lin3e233_word lin3e233_mark lin3e233_train lin3e366_train lin3r_rules lin3t_round
 lin3c3_marker lin3e394_cross lin3e38_lvk.
Local Open Scope nat_scope.
Lemma enough_cross q e b :
 scales3 q (e-2) -> (power e<=Z.of_nat b)%Z -> chargeD q (e-2)<=b.
Proof.
 intros [H J] B. unfold chargeD,z3. unfold power in B.
 pose proof (lin3e38_lvk.p4_lin (e+2) ltac:(lia)). replace (Z.of_nat (e+3)) with (Z.succ (Z.of_nat (e+2))) in B by lia. rewrite Z.pow_succ_r in B by lia. lia.
Qed.

Theorem odd_cross q e b r c l I j :
 scales3 q (e-2) -> (power e<=Z.of_nat b)%Z ->
 lin3e233_middle.middle q I -> holding (firstOdd q I) j l (mk6 *> trainE e b r) c ->
 exists dst, c -[tm]->* dst /\ before_drop q (e-2) I j l b r dst.
Proof.
 intros A Paid M (W & N & n & RepW & Cost & ->).
 destruct (cross_only q (e-2) _ _ _ b A M RepW (enough_cross q e b A Paid) l n r)
    as (dst & Run & End).
 exists dst. split.
 - unfold trainE. replace (e-1) with (S (e-2)) by (destruct A;lia). exact Run.
 - rewrite <-Cost. exact End.
Qed.
End lin3e394_odd.

Module lin3e401_far.
Import List lin3r_round lin3b1_jump lin3c3_marker lin3d25_train lin3s11_tape lin3e51_wake lin3e126_dv lin3e91_sweep lin3e96_ind.
Local Open Scope nat_scope.
Lemma finish_train k :
 mk6 *> lin3s11_tape.trainS (1+k) k (rs (tl0 lin3e52_odd.WdV) 0inf) =
 trainR (dts (2+k)) (Dv *> 0inf).
Proof.
 induction k as [|k IH].
 - vm_compute. reflexivity.
 - rewrite !Nat.add_succ_r.
   cbn [lin3s11_tape.trainS Nat.pred dts trainR].
   rewrite LpN_eq,N2Nat.inj_mul,Nat2N.id.
   change (N.to_nat 6) with 6. rewrite <-IH. reflexivity.
Qed.
Theorem far_odd_train P : 2<=P ->
 farS (FarO P)=trainR (dts P) (Dv *> 0inf).
Proof.
 intros H. cbn [farS]. unfold lin3e91_sweep.XO.
 pose proof (lin3e56_memo.retV_den (lin3s14_ltape.toksN 2 (P-2)) [] (rs (tl0 lin3e52_odd.WdV) 0inf)) as T.
 rewrite lin3s14_ltape.retV_toks, lin3s11_tape.regRuns_den in T. cbn [lin3b2_rle.den] in T.
 unfold lin3s3_vdesc.vKN. rewrite <- T. replace (2+(P-2)-1) with (1+(P-2)) by lia.
 pose proof (finish_train (P-2)) as E.
 replace (2+(P-2)) with P in E by lia. exact E.
Qed.
End lin3e401_far.

Module lin3e401_second.
Import List lin3e82_word lin3e116_abs lin3e213_train lin3e93_sweep lin3e401_first.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma first_bounds q p I : enoughV q p I ->
 let J:=firstV q p I in
 4*p4 (S p)<=J /\
 match bres I with 1%nat => Nat.even (bres J)=true | _ => bres J=2%nat end.
Proof.
 intros (Budget & Low & High) J.
 destruct (bres_spec I) as (x & E & R).
 destruct (bres_spec J) as (y & F & S0a).
 assert (N:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 unfold J,firstV,priceV in *. rewrite !fourS in *.
 destruct (bres I) as [|[|[|[|b]]]];try lia.
 all: match goal with |- context [bres ?z] => destruct (bres z) as [|[|[|[|c]]]] end;
  cbn [Nat.even] in *;split;try reflexivity;(clear - Budget E F High N R S0a;lia).
Qed.
Lemma next_marker q p I : enoughV q p I ->
 vmk (oneV q p I) (6*lin3e0_fastphi.LpF p)%N=Some (twoV q p I).
Proof.
 intro E. pose proof (first_bounds _ _ _ E) as (A & R).
 destruct E as (B & _).
 assert (N:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 unfold oneV,twoV,branchK,branchH,pairV,priceV. cbv zeta.
 destruct (bres I) as [|[|[|b]]];cbn [Nat.eqb].
 all: unfold vmk;cbv zeta;rewrite sixLz,<-p4_eq;unfold lval;cbn [hv].
 all: try rewrite R.
 all: rewrite fourS in A;rewrite !fourS.
 all: try (repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end;reflexivity).
 destruct (bres_spec (firstV q p I)) as (_ & _ & T).
 destruct (bres (firstV q p I)) as [|[|[|[|c]]]];try discriminate;try lia;
 repeat match goal with |- context[(?x <=? ?y)%Z] =>
   rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end;reflexivity.
Qed.
End lin3e401_second.

Module lin3e401_through.
Import List lin3e116_abs lin3e17_val lin3e213_train lin3e93_sweep lin3e401_first lin3e401_second.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma after_pair q p I : enoughV q p I ->
 bres (pairV q p I)=2%nat /\ p4 p<=pairV q p I.
Proof.
 intro E. pose proof (first_bounds _ _ _ E) as (A & R).
 destruct E as (B & _).
 assert (N:0<=mqZ (Z.of_nat q)) by (unfold mqZ;nia).
 destruct (bres_spec (firstV q p I)) as (u & U & _).
 destruct (bres_spec (pairV q p I)) as (v & V & L).
 unfold pairV,priceV in *. rewrite !fourS in *.
 destruct (bres I) as [|[|[|b]]];cbn [Nat.eqb] in *;lia.
Qed.
Definition outV q p I : sst :=
 (branchK I,branchH I,(p+S q)%nat,trv p (pairV q p I)).
Theorem through_far q p I : enoughV q p I ->
 vtrain (KV,[0%nat],q,I) (dtsN (S (S p)))=Some (outV q p I).
Proof.
 intro E. destruct (after_pair _ _ _ E) as (R & A).
 rewrite !dtsN_S. cbn [vtrain]. rewrite (first_marker _ _ _ E),(next_marker _ _ _ E).
 unfold twoV,outV. apply train_ends.
 - unfold ordinary,branchK. rewrite R.
   destruct (Nat.eqb (bres I) 1);auto with arith.
 - pose proof (four_pos p).
   pose proof (trv_credit p (pairV q p I) 2 ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3e401_through.

Module lin3e402_band.
Import List lin3e116_abs lin3e214_end lin3e213_train lin3e401_first lin3e401_through lin3e401_scale lin3e126_foldz lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition weightV I := if Nat.eqb (bres I) 1 then 2 else 4.
Lemma pair_band q p I : enoughV q p I ->
 p4 p<=pairV q p I /\ pairV q p I+8*p4 p<=weightV I*p4 (S q).
Proof.
 intro E. split;[exact (proj2 (after_pair _ _ _ E))|].
 destruct E as (B & L & U).
 pose proof (four_pos p).
 unfold pairV,weightV,firstV,priceV. cbv zeta. rewrite !fourS in *.
 destruct (bres I) as [|[|[|d]]];cbn [Nat.eqb];lia.
Qed.
(* Width and credit across the same train, regardless of the
   turning rule that supplied its input or the end that follows. *)
Lemma scaled_interval q p I c :
 (10<=p)%nat -> p4 p<=I -> I+8*p4 p<=c*p4 q ->
 4*p4 p<=trv p I /\ trv p I+4*p4 p<=c*p4 (p+q).
Proof.
 intros P L U. pose proof (trv_formula p I) as T. pose proof (four_pos p).
 assert (A:1000<=p4 p) by (pose proof (scale_square p P);nia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) L).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) U).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) A).
 rewrite p4plus. replace (c*(p4 p*p4 q)) with (p4 p*(c*p4 q)) by ring. lia.
Qed.
Lemma train_band q p I : (10<=p)%nat -> enoughV q p I ->
 let y:=(p+S q)%nat in let t:=trv p (pairV q p I) in
 4*p4 p<=t /\ t+4*p4 p<=weightV I*p4 y.
Proof.
 intros P E y t. destruct (pair_band _ _ _ E) as (L & U).
 exact (scaled_interval _ _ _ _ P L U).
Qed.
Lemma clearance q p : far_scale q p ->
 let y:=Z.of_nat (p+S q) in
 4*(mdeZ y+1)+32*y+80<=2*p4 p /\
 4*(mdvZ y+1)+32*y+80<=2*p4 p.
Proof.
 intros (P & U & L) y.
 pose proof (scale_square p P).
 unfold mdeZ,mdvZ. split;nia.
Qed.
End lin3e402_band.

Module lin3e402_end.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e107_cfold lin3e126_foldz lin3e126_dv lin3e136_fs
 lin3e402_gate lin3e51_wakef lin3e12_place lin3d27_death lin3c3_marker lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition died y l X :=
 ls l [2;X] {{C}}> [S1] *> [S0]^^(6*Lp y+2) *>
   trainR (dtr y) (mk6 *> [S0]^^6 *> Ddeath *> 0inf).
Definition frozen y l X :=
 lin3w_wipe.CHr l [] (repeat Tp X) (fzB (S y) (tc tE *> 0inf)).
Lemma end_one y t g W G l n :
 let s:sst:=(K1,[],y,t) in
 vendV s g=Some (K1,[0%nat],S y,(oneEnd y t-Z.of_N g)%Z) ->
 (12*Z.of_nat (S y)<=oneEnd y t-Z.of_N g)%Z -> 1<=y ->
 Rep s W G ->
 exists X, cfgS s W l n ([S0]^^(N.to_nat G) *> Dv *> 0inf) -[tm]->+ died y l X /\
 (Z.of_nat X=Z.of_nat (n+clS s W+N.to_nat G+10)+oneEnd y t+p4 (S (S y))-4*Z.of_nat (S y)-4)%Z.
Proof.
 intros s F H A R.
 pose proof (lin3f79_base.vobjZC_ok s (ZV [] g) _ F) as Step.
 destruct (death_1_blank _ _ _ (S y) _ ltac:(lia) 0 Step ltac:(rewrite Nat2Z.inj_0,Z.mul_0_l,Z.add_0_r;exact H) W G R l n)
   as (X & Run & Price).
 cbn [objZ map trainR] in Run. rewrite zinf in Run. replace (S y-1) with y in Run by lia.
 exists X. split;[exact Run|]. cbn [olenZ1 tlenN] in Price. lia.
Qed.
Lemma end_even y t g W G l n :
 let s:sst:=(KE,[0%nat],y,t) in
 vendV s g=Some (KE,[],S (S y),(evenEnd y t-Z.of_N g)%Z) ->
 (12*Z.of_nat (S (S y))<=evenEnd y t-Z.of_N g)%Z ->
 Rep s W G ->
 exists X, cfgS s W l n ([S0]^^(N.to_nat G) *> Dv *> 0inf) -[tm]->+ frozen y l X /\
 (Z.of_nat X=Z.of_nat (n+clS s W+N.to_nat G+10)+evenEnd y t-4*Z.of_nat (S (S y))-4-Z.of_nat (tlen tE))%Z.
Proof.
 intros s F H R.
 pose proof (lin3f79_base.vobjZC_ok s (ZV [] g) _ F) as Step.
 destruct (freeze_P_blank _ _ _ (S (S y)) _ ltac:(lia) KE ltac:(discriminate) Step H W G R l [] n)
   as (X & Run & Price).
 cbn [objZ map trainR] in Run. rewrite zinf in Run. replace (S (S y)-1) with (S y) in Run by lia.
 exists X. split;[exact Run|]. cbn [olenZ1 tlenN kT] in Price. lia.
Qed.
End lin3e402_end.

Module lin3e402_finish.
Import lin3r_rules lin3t_round lin3b1_jump lin3e107_cfold lin3e116_abs lin3e213_train lin3e401_first lin3e401_through lin3e401_scale lin3e126_dv
 lin3e402_end lin3e402_gate lin3e126_foldz lin3e402_band lin3e292_train lin3e214_end lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition outcome (one:bool) y t l B dst :=
 exists X, if one then
   dst=died y l X /\
   (Z.of_nat X=Z.of_nat (B+10)+oneEnd y t+p4 (S (S y))-4*Z.of_nat (S y)-4)%Z
 else
   dst=frozen y l X /\
   (Z.of_nat X=Z.of_nat (B+10)+evenEnd y t-4*Z.of_nat (S (S y))-4-Z.of_nat (tlen tE))%Z.
Lemma finish_lane q p (o:bool) t W G l n :
 let y:=p+S q in let s:=lane o y t in
 10<=p -> q<=3*p -> bres t=2 ->
 (4*p4 p<=t /\ t+4*p4 p<=(if o then 2 else 4)*p4 y)%Z -> Rep s W G ->
 exists dst, cfgS s W l n ([S0]^^(N.to_nat G) *> Dv *> 0inf) -[tm]->+ dst /\
 outcome o y t l (n+clS s W+N.to_nat G) dst.
Proof.
 intros y s P Q M (Low & High) R. pose proof (scale_square p P).
 set (g:=Z.to_N (2*p4 p)).
 assert (Eq:Z.of_N g=(2*p4 p)%Z) by (unfold g;pose proof (four_pos p);lia).
 unfold s,lane,tag,headAt in R |- *. destruct o.
 - destruct (one_gate y t g ltac:(lia) ltac:(unfold mdvZ;nia) M ltac:(lia) ltac:(lia)) as (Test & Bound).
   destruct (end_one y t g W G l n Test Bound ltac:(lia) R) as (X & Run & Price).
   eexists. split;[exact Run|]. exists X. exact (conj eq_refl Price).
 - destruct (even_gate y t g ltac:(lia) ltac:(unfold mdeZ;nia) M ltac:(lia) ltac:(lia)) as (Test & Bound).
   destruct (end_even y t g W G l n Test Bound R) as (X & Run & Price).
   eexists. split;[exact Run|]. exists X. exact (conj eq_refl Price).
Qed.
(* Only the final marker and the interpretation of its result depend
   on which kind of far end follows the train. *)
Definition far_end marker (result:bool->nat->Z->side->nat->Q*tape->Prop) :=
 forall q p I W G l n,
 let y:=p+S q in let t:=trv p (pairV q p I) in let s:=outV q p I in
 far_scale q p -> enoughV q p I -> Rep s W G ->
 exists dst, cfgS s W l n ([S0]^^(N.to_nat G) *> marker *> 0inf) -[tm]->+ dst /\
 result (Nat.eqb (bres I) 1) y t l (n+clS s W+N.to_nat G) dst.
Theorem finish_far_train : far_end Dv outcome.
Proof.
 intros q p I W G l n y t s (P & Q & _) E R.
 refine (finish_lane q p (Nat.eqb (bres I) 1) t W G l n P Q _ (train_band _ _ _ P E) R).
 unfold t. destruct p;[lia|apply bres_trv].
Qed.
End lin3e402_finish.

Module lin3e403_walk.
Import lin3r_rules lin3e107_cfold lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e394_cross lin3e116_abs lin3e213_train lin3e401_first
 lin3e401_through lin3e401_scale lin3e96_ind lin3e401_far lin3e402_finish lin3d25_train lin3e51_wake lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition paid_out (result:bool->nat->Z->side->nat->Q*tape->Prop) q e p I b j l dst :=
 let x:=e-2 in let z:=sizeD q x in
 let J:=(valueD x I-Z.of_nat b)%Z in
 result (Nat.eqb (b mod 4) 1) (p+S z) (trv p (pairV z p J)) l
  (j+trainMass (S (S x))+14+b+trainMass (S (S p))) dst.
Theorem far_exit q e p I b j l src marker result :
 far_end marker result ->
 scales3 q (e-2) -> far_scale (sizeD q (e-2)) p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 lin3e233_middle.middle q I ->
 before_drop q (e-2) I j l b (trainR (dts (S (S p))) (marker *> 0inf)) src ->
 exists dst, src -[tm]->+ dst /\ paid_out result q e p I b j l dst.
Proof.
 intros Finish Scale Size Top Mid (W & n & g & RepW & -> & _ & _ & Bal).
 set (x:=e-2) in *. set (z:=sizeD q x) in *.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E. fold x z in E.
 destruct (vtrainC_ok _ _ _ (through_far z p _ E) W _ RepW l n (marker *> 0inf))
   as (Y & h & v & RepY & Run & Count).
 rewrite Nat2N.id,dts_dtsN in Run. rewrite Nat2N.id in Count.
 destruct (Finish _ _ _ Y h l v Size E RepY) as (dst & Move & Out).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Move)|].
 rewrite Count,crossed_residue in Out. unfold paid_out. fold x z.
 replace (j+trainMass (S (S x))+14+b) with (n+cl KV [0] W+g) by lia.
 exact Out.
Qed.
Theorem costed q e p I b j l src :
 scales3 q (e-2) -> far_scale (sizeD q (e-2)) p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 lin3e233_middle.middle q I ->
 before_drop q (e-2) I j l b (farS (FarO (S (S p)))) src ->
 exists dst, src -[tm]->+ dst /\ paid_out outcome q e p I b j l dst.
Proof.
 intros Scale Size Top Mid B. rewrite far_odd_train in B by lia.
 exact (far_exit _ _ _ _ _ _ _ _ _ _ finish_far_train Scale Size Top Mid B).
Qed.
End lin3e403_walk.

Module lin3e138_frz1c.
Import List lin3c3_marker lin3e51_wakef lin3e107_cfold lin3e138_life1.
Local Open Scope nat_scope.
Definition fz1L (p x : nat) : list sym := fzBL p 0 ++ [S1] ++ [S0]^^x.
Lemma fz1_L p x r : fzB p ([S1] *> [S0]^^x *> r) = fz1L p x *> r.
Proof. unfold fz1L. rewrite !Str_app_assoc. exact (fzB_L p 0 ([S1] *> [S0]^^x *> r)). Qed.
Definition fb1L (p g : nat) : list sym := trainL (lin3e12_place.dtr p) ++ mk6 ++ [S0]^^6 ++ lin3d27_death.Ddeath ++ [S0]^^g.
Lemma fb1_L p g r : fbehind1 p g r = fb1L p g *> r.
Proof. unfold fbehind1, fb1L. rewrite trainR_L, !Str_app_assoc. reflexivity. Qed.
End lin3e138_frz1c.

Module lin3e605_wake.
Import lin3r_rules lin3k_phi lin3e82_word lin3e107_cfold lin3e51_wakef lin3e98_frz0 lin3e131_frzv3 lin3e138_frz1 lin3e138_frz1c lin3e138_life1
 lin3e136_gap lin3e213_train lin3e214_end lin3e401_first lin3e401_scale lin3e93_sweep.
Local Open Scope nat_scope.
Definition wakePrice q := 4*(mv3 (2*q) q+1)+12*q.
Definition wakeValue q I := ((-I+3*Z.of_nat (bres I)+4+4*p4 q)/2)%Z.
Definition wakeState q p I : sst :=
 (KE,[],q,(wakeValue q I-Z.of_nat (6*Lp p))%Z).
Local Opaque p4 Lp bres.
Lemma wake_space q p I :
 far_scale q p -> enoughV q p I ->
 1<=p /\ (24<=lval [0%nat] q I /\
 lval [0%nat] q I+2*Z.of_nat (wakePrice q)<=4*p4 q)%Z /\
 wakePrice q<=6*Lp p.
Proof.
 intros (P & U & L) (_ & X & Y).
 pose proof (lin3e214_end.scale_square p P) as D.
 pose proof (p4_Lp p) as A. rewrite fourS in A. rewrite (fourS (S p)),(fourS p) in X,Y. rewrite (fourS q) in Y.
 destruct (bres_spec I) as (d & R & B).
 unfold lval. change (hv [0]) with 0%Z. rewrite Z.mul_0_l.
 assert (Z.of_nat q*Z.of_nat q<=9*Z.of_nat p*Z.of_nat p)%Z by nia.
 assert (J:(Z.of_nat (wakePrice q)<=p4 p)%Z).
 { clear - D H U P. unfold wakePrice,mv3. repeat (rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul). lia. }
 pose proof (four_pos p). split;[lia|]. split.
 - split.
   + lia.
   + lia.
 - lia.
Qed.
Theorem counted_one q p I g :
 far_scale q p -> enoughV q p I -> 2<=bres I<=3 ->
 forall W G, Rep (KV,[0],q,I) W G -> forall l n r,
 exists W' G' n', Rep (wakeState q p I) W' G' /\
 cfgS (KV,[0],q,I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S1] *> [S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS (wakeState q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehind1 p g r) /\
 n'+clS (wakeState q p I) W'+N.to_nat G'+length (fb1L p g)=
 n+clS (KV,[0],q,I) W+N.to_nat G+length (fz1L p (Nfz p+g)).
Proof.
 intros S0a V H W G R.
 destruct (wake_space _ _ _ S0a V) as (P & (A & B) & C).
 destruct (landingC KV [0] q I W G R ltac:(lia)) as (X & NE & L & E & D & Run).
 eapply (fin_stepC KV [0] I W G KE [] q (wakeValue q I) (6*Lp p) (wakePrice q)
    X (fun r=>fzB p ([S1] *> [S0]^^(Nfz p+g) *> r)) (fbehind1 p g)
    (fz1L p (Nfz p+g)) (fb1L p g) (fz1_L p _) (fb1_L p g) Run C).
 unfold wakePrice in B,C |- *. rewrite p4_eq in B.
 destruct (frozen1_V_g23_law_hd p P _ g (frz_room0 p) (bres I) 0 X H
   ltac:(lia) NE ltac:(lia) ltac:(rewrite L;lia) ltac:(rewrite L;lia))
   as (Y & k & c & _ & _ & M & F & Cost & Path).
 rewrite L in M,F,Cost.
 exists Y,k,c. split;[intro J;rewrite J in M;cbn [length] in M;destruct S0a;lia|].
 split;[exact M|]. split;[reflexivity|]. split;[|exact (conj Cost Path)].
 unfold wakeValue. rewrite p4_eq. lia.
Qed.
End lin3e605_wake.

Module lin3e605_rear.
Import lin3r_rules lin3e605_wake lin3e401_scale lin3e401_first lin3e394_cross lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train
 lin3e107_cfold lin3e138_life1 lin3e138_frz1c lin3e98_frz0 lin3e51_wakef lin3e44_reach lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Definition one_done q e p b I j l dst :=
 let x:=e-2 in let z:=sizeD q x in
 exists W G n,
 let J:=(valueD x I-Z.of_nat b)%Z in let s:=wakeState z p J in
 lin3e233_middle.middle q I /\ enoughV z p J /\
 Rep s W G /\
 n+clS s W+N.to_nat G+length (fb1L p 0)=
 j+trainMass (S (S x))+14+b+length (fz1L p (Nfz p+0)) /\
 dst=cfgS s W l n ([S0]^^(N.to_nat G) *> fbehind1 p 0 0inf).
Theorem take_one q e p b src left I j :
 scales3 q (e-2) -> far_scale (sizeD q (e-2)) p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> 2<=b mod 4 ->
 lin3e233_middle.middle q I ->
 before_drop q (e-2) I j left b (fzB p ([S1] *> 0inf)) src ->
 exists dst, src -[tm]->* dst /\ one_done q e p b I j left dst.
Proof.
 intros Scale Size Top B Mid Before.
 destruct Before as (W & n & g & RepW & Eq & Room & Cost & Bal).
 set (x:=e-2) in *. set (z:=sizeD q x) in *.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E. fold x z in E.
 assert (R:2<=bres (valueD x I-Z.of_nat b)<=3).
 { rewrite crossed_residue. pose proof (Nat.mod_upper_bound b 4 ltac:(lia)). lia. }
 destruct (counted_one z p _ 0 Size E R W _ RepW left n 0inf)
   as (Y & h & v & RepY & Run & Count).
 rewrite Nat2N.id,lin3e44_reach.zeros_blank in Run.
 rewrite Nat2N.id in Count.
 eexists. split;[rewrite Eq;exact Run|].
 exists Y,h,v.
 split;[exact Mid|]. split;[exact E|]. split;[exact RepY|].
 split;[|reflexivity]. etransitivity;[exact Count|]. unfold trainMass. fold x. cbn [clS]. unfold trainMass in Bal. lia.
Qed.
End lin3e605_rear.

Module lin3e605_split.
Import lin3r_rules lin3e476_step.
Local Open Scope nat_scope.
Definition farSize (bare:bool) u := if bare then u-1 else u-2.
End lin3e605_split.

Module lin3e611_train.
Import lin3e213_train lin3e401_scale lin3k_phi lin3e136_gap lin3e82_word lin3e17_val lin3e401_first lin3e605_wake lin3e116_abs lin3e51_sweepv
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition residueValue q p I := wakeValue q I-Z.of_nat (6*Lp p).
Definition endValue q p I := 64*trv p (residueValue q p I)+80.
Definition endSize (q p:nat) := (3+(p+q))%nat.
Local Opaque bres p4 Lp.
Lemma start_bound q p I : enoughV q p I ->
 56*p4 p<=residueValue q p I /\ (bres (residueValue q p I)<3)%nat.
Proof.
 intros (_ & _ & A). destruct (bres_spec I) as (a & E & B).
 destruct (bres_spec (residueValue q p I)) as (c & C & D).
 pose proof (p4_Lp p) as P. rewrite (fourS (S p)),(fourS p),(fourS q) in A. rewrite fourS in P.
 assert (W:wakeValue q I=2*(a+Z.of_nat (bres I)+1+p4 q)).
 { unfold wakeValue. lia. }
 split.
 - unfold residueValue. rewrite W. lia.
 - remember (bres (residueValue q p I)) as r. unfold residueValue in C. rewrite W in C. lia.
Qed.
(* Both incoming forms leave a KE train followed by Dd. A known small
   residue suffices, or the first gap can pay for every residue. *)
Lemma plain_train q p I :
 (1<=p)%nat -> 56*p4 p<=I ->
 ((bres I<3)%nat \/ 16*Z.of_nat q+26<=p4 p) ->
 vobj (KE,[],q,I) (OA (dtsN p) 0)=Some (KV,[],endSize q p,64*trv p I+80).
Proof.
 intros P H D. pose proof (four_pos p).
 assert (A:ordinary KE q I p).
 { left. split;[reflexivity|rewrite <-p4_eq;lia]. }
 pose proof (trv_credit p I 2 ltac:(lia) ltac:(lia)) as T.
 cbn [vobj]. rewrite (train_ends _ [] _ _ _ A ltac:(lia)).
 unfold vend,lval. destruct p;[lia|]. rewrite bres_trv. cbn [hv Nat.ltb Nat.even andb].
 match goal with |- context[(?x <=? ?y)%Z] => rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end. change (Z.of_N 0) with 0.
 rewrite Z.sub_0_r. reflexivity.
Qed.
Lemma after_wake q p I : far_scale q p -> enoughV q p I ->
 vobj (wakeState q p I) (OA (dtsN p) 0)=Some (KV,[],endSize q p,endValue q p I).
Proof.
 intros (P & _ & _) E. destruct (start_bound _ _ _ E) as [A B].
 apply plain_train;[lia|exact A|left;exact B].
Qed.
End lin3e611_train.

Module lin3e610_bound.
Import lin3e213_train lin3e233_mark lin3e233_middle lin3e233_train lin3e366_train lin3e401_first lin3e116_abs lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 bres.
Lemma cross_top q x I b : scales3 q x -> lin3e233_middle.middle q I ->
 4*(valueD x I-Z.of_nat b)<=3*p4 (S (sizeD q x))+608.
Proof.
 intros A B. pose proof (train3_range _ _ _ A B) as (_ & _ & H).
 unfold valueD,sizeD. change (3+z3 q x)%nat with (S (S (S (z3 q x)))).
 rewrite !fourS. lia.
Qed.
Lemma pair_top z p J :
 (10<=p)%nat -> 4*J<=3*p4 (S z)+608 -> bres J<>1%nat ->
 pairV z p J+2<=3*p4 (S z).
Proof.
 intros P C M. pose proof (scale_square p P).
 unfold pairV,firstV,priceV. cbv zeta. rewrite !fourS in *.
 destruct (bres J) as [|[|[|r]]];cbn [Nat.eqb];lia.
Qed.
Lemma tail_top z p J :
 (10<=p)%nat -> 4*J<=3*p4 (S z)+608 -> bres J<>1%nat ->
 trv p (pairV z p J)<=3*p4 (p+S z).
Proof.
 intros P C M. pose proof (pair_top _ _ _ P C M) as H.
 pose proof (trv_formula p (pairV z p J)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) (Z.lt_le_incl _ _ (four_pos p)) H).
 rewrite p4plus. nia.
Qed.
End lin3e610_bound.

Module lin3e609_zero.
Import lin3r_rules lin3b1_jump lin3c1_entry lin3e136_gap lin3e15_psi lin3e17_any lin3k_phi lin3s7_blk lin3t_round lin3e82_word lin3e107_cfold
 lin3e51_wakef lin3e138_frz1c lin3e133_frzb lin3e93_sweep.
Local Open Scope nat_scope.
Definition rearBlock (P : nat) : list ps := blk P (Lp P - 2).
Lemma rearBlock_facts P : 1 <= P -> okG (rearBlock P) /\ length (rearBlock P) = P /\ rearBlock P <> [] /\
  (Ew (rearBlock P) + Z.of_N (cellsW (rearBlock P)) = p4 (S P) - 2 * Z.of_nat P - 7)%Z.
Proof.
  intro Hp. pose proof (Lp_ge5 P Hp) as H5. unfold rearBlock.
  assert (HN : (N.of_nat (Lp P - 2) < LpN P)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk P (Lp P - 2))) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  assert (HL : length (blk P (Lp P - 2)) = P) by apply blk_len.
  split; [exact Hok|]. split; [exact HL|]. split; [intro E; rewrite E in HL; cbn in HL; lia|].
  destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E3. rewrite Ew_Ev, HL in E3.
  rewrite <- blkN_eq in E3 at 1. rewrite idx_blkN in E3 by exact HN. rewrite p4_Lp. lia.
Qed.
Definition joinedWord p X := X ++ pC :: pA :: rearBlock p.
Lemma zero_glue p X : 1<=p -> X<>[] ->
 forall l n r, cfgK KV [0] X l n (fz1L p 0 *> r) =
 cfgK K1 [0] (joinedWord p X) l n r.
Proof.
 intros P N l n r. rewrite <-fz1_L. unfold cfgK.
 change (cfgR l n (regV [0] X) (tc (vtail X) *> fzB p ([S1] *> r)) =
   cfgR l n (regP [0] (joinedWord p X)) (tc tE *> [S1] *> r)).
 unfold cfgR,CHr. rewrite (frozen_V_g0_ident p [0] X _ P N). reflexivity.
Qed.
Lemma zero_cost p X : 1<=p -> X<>[] ->
 cl K1 [0] (joinedWord p X)=cl KV [0] X+length (fz1L p 0).
Proof.
 intros P N. pose proof (conserve_K KV [0] X 0 (fz1L p 0) K1 [0] (joinedWord p X) 0 []
    (fun l r=>eq_ind _ (fun c=>c -[tm]->* cfgK K1 [0] (joinedWord p X) l 0 r)
      (evstep_refl _ _) _ (eq_sym (zero_glue p X P N l 0 r)))) as E.
 cbn [length] in E. lia.
Qed.
End lin3e609_zero.

Module lin3e609_value.
Import lin3b1_jump lin3e136_gap lin3e17_any lin3k_phi lin3s7_blk lin3e82_word lin3e138_frz1c lin3e136_dv lin3e213_train lin3e609_zero lin3e93_sweep.
Local Open Scope nat_scope.
Lemma zero_length p : 1<=p ->
 length (fz1L p 0)=6*p+N.to_nat (cellsW (rearBlock p))+18.
Proof.
 intros P. set (X:=[pA]). assert (N:X<>[]) by discriminate. destruct (rearBlock_facts p P) as (_ & L & _).
 pose proof (zero_cost p X P N) as C.
 rewrite cl_P in C by (try discriminate;reflexivity).
 rewrite cl_V in C by (try reflexivity;assumption).
 change (hc [0]) with 3 in C. change (tlen (kT K1)) with 1 in C.
 unfold joinedWord in C. rewrite length_app,cellsW_app in C.
 cbn [length cellsW ccl] in C. rewrite L in C. lia.
Qed.
Definition jointValue p I :=
 (p4 p*(16*I+32)+4*Z.of_nat p+11-Z.of_nat (length (fz1L p 0)))%Z.
Lemma zero_value p X : 1<=p -> X<>[] ->
 Ew (joinedWord p X)=jointValue p (Ew X).
Proof.
 intros P N. destruct (rearBlock_facts p P) as (_ & L & _ & E).
 rewrite fourS in E. unfold jointValue,joinedWord.
 rewrite (zero_length p P).
 change (pC :: pA :: rearBlock p) with ([pC;pA] ++ rearBlock p).
 rewrite Ew_app,Ew_app,!length_app,L.
 change (Ew [pC;pA]) with 28%Z.
 replace (Z.of_nat (length [pC;pA]+p)) with (Z.of_nat p+2)%Z by (cbn [length];lia).
 rewrite Z.pow_add_r by lia. rewrite <-p4_eq.
 change (4^2)%Z with 16%Z. ring_simplify. lia.
Qed.
End lin3e609_value.

Module lin3e609_glue.
Import lin3r_rules lin3k_phi lin3e82_word lin3e107_cfold lin3e51_wakef lin3e138_frz1c lin3e609_zero lin3e609_value lin3e93_sweep.
Local Open Scope nat_scope.
Definition zeroState q p I : sst := (K1,[0],q+p+2,jointValue p I).
Theorem zero_fold q p I : 1<=p -> (0<=I)%Z -> bres I=0 ->
 StepOKC (KV,[0],q,I) (fun r=>fzB p ([S1] *> r)) (length (fz1L p 0)) (zeroState q p I).
Proof.
 intros P B H W G R l n r.
 assert (V:lval [0] q I=I).
 { unfold lval. rewrite H. change (hv [0]) with 0%Z. lia. }
 destruct (landingC KV [0] q I W G R ltac:(lia))
  as (X & N & L & E & D & Run). rewrite H in Run.
 destruct (Run l n (fz1L p 0 *> r)) as (a & Path & Mass).
 exists (joinedWord p X),0%N,a. split.
 - unfold zeroState,Rep. split.
   + unfold joinedWord. intro T. apply app_eq_nil in T. tauto.
   + split.
     * unfold joinedWord. rewrite length_app. cbn [length]. unfold rearBlock. rewrite blk_len. lia.
     * split;[reflexivity|]. unfold Eh. rewrite zero_value by assumption.
       rewrite D,V. change (hv [0]) with 0%Z. lia.
 - split.
   + change (cfgK KV [0] W l n ([S0]^^(N.to_nat G) *> fz1L p 0 *> r) -[tm]->*
       cfgK KV [0] X l a (fz1L p 0 *> r)) in Path.
     rewrite (zero_glue p X P N l a r) in Path.
     rewrite <- (fz1_L p 0 r) in Path. exact Path.
   + cbn [clS zeroState]. rewrite zero_cost by assumption. lia.
Qed.
End lin3e609_glue.

Module lin3e609_death.
Import lin3r_rules lin3e107_cfold lin3e51_wakef lin3e138_frz1c lin3e213_train lin3e401_first lin3e401_scale lin3e609_zero lin3e609_value lin3e609_glue
 lin3e136_fs lin3e402_end lin3e88_pure lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 bres.
Lemma joint_room q p I : far_scale q p -> enoughV q p I ->
 (0<=I /\ 12*Z.of_nat (q+p+2)<=jointValue p I)%Z.
Proof.
 intros (A & U & B) (L & H & _).
 pose proof (four_pos p). rewrite !fourS in H.
 assert (K:(Z.of_nat (length (fz1L p 0))<=9*Z.of_nat p+18)%Z).
 { rewrite zero_length by lia.
   destruct (rearBlock_facts p ltac:(lia)) as (_ & V & _).
   pose proof (lin3e88_pure.cellsW_le (rearBlock p)). rewrite V in H1. lia. }
 assert (D:(0<=mqZ (Z.of_nat q))%Z) by (unfold mqZ;nia).
 assert (F:(32*p4 p<=p4 p*(16*I+32))%Z) by nia.
 unfold jointValue. lia.
Qed.
Definition zeroToken q p I B :=
 (Z.of_nat B+p4 p*(16*I+32)+p4 (S (q+p+2))-4*Z.of_nat q-1)%Z.
Theorem zero_death q p I W G l n :
 far_scale q p -> enoughV q p I -> bres I=0 -> Rep (KV,[0],q,I) W G ->
 exists X, cfgS (KV,[0],q,I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S1] *> 0inf))
   -[tm]->+ died (p+S q) l X /\
 (Z.of_nat X=zeroToken q p I (n+cl KV [0%nat] W+N.to_nat G))%Z /\
 (p4 (S (S (p+S q)))<=Z.of_nat X-2)%Z.
Proof.
 intros Scale E M R.
 destruct (joint_room _ _ _ Scale E) as [P A].
 pose proof (zero_fold q p I ltac:(destruct Scale;lia) P M) as F.
 destruct (death_1_blank _ _ _ (q+p+2) (jointValue p I) ltac:(lia) 0 F
    ltac:(rewrite Nat2Z.inj_0,Z.mul_0_l,Z.add_0_r;exact A) W G R l n)
    as (X & Run & Price).
 replace (q+p+2-1) with (p+S q) in Run by lia.
 exists X. split;[exact Run|]. cbn [clS] in Price. split.
 - unfold zeroToken. unfold jointValue in Price. lia.
 - replace (S (p+S q)) with (q+p+2) by lia. lia.
Qed.
End lin3e609_death.

Module lin3e422_cap.
Import List lin3e116_abs lin3e213_train lin3e401_first lin3e401_scale lin3e126_foldz lin3e402_end lin3e402_gate lin3e402_band lin3e402_finish lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma train_bounds q p I l B dst :
 far_scale q p -> enoughV q p I -> bres I=1 -> (Z.of_nat (B+10)<=p4 (p+S q))%Z ->
 outcome true (p+S q) (trv p (pairV q p I)) l B dst ->
 exists X, dst=died (p+S q) l X /\
 (p4 (S (S (p+S q)))<=Z.of_nat X-2 /\ Z.of_nat X<=16*p4 (S (p+S q)))%Z.
Proof.
 intros Scale E M Cap (X & Eq & Pay). exists X. split;[exact Eq|].
 pose proof (train_band _ _ _ (proj1 Scale) E) as (Low & High).
 pose proof (clearance _ _ Scale) as (_ & A1).
 unfold weightV in High. rewrite M in High. cbn [Nat.eqb] in High.
 set (y:=p+S q) in *.
 pose proof (four_pos p).
 assert (C: (0<=mdvZ (Z.of_nat y))%Z) by (unfold mdvZ;nia).
 unfold oneEnd in Pay. rewrite !fourS in Pay |- *. lia.
Qed.
End lin3e422_cap.

Module lin3e620_ceil.
Import lin3e422_cap lin3e213_train lin3e214_end lin3e216_room lin3e233_mark lin3e233_train lin3e366_train lin3e38_lvk lin3e401_scale lin3e197_span
 lin3e233_middle lin3e242_fall lin3e402_end lin3e403_walk lin3k_phi lin3w_wipe lin3e93_sweep.
Local Open Scope nat_scope.
Lemma paid_ceiling q x p j b :
 let z:=sizeD q x in let y:=p+S z in
 scales3 q x -> far_scale z p ->
 (Z.of_nat j<=8*p4 q)%Z -> (Z.of_nat b<=p4 (z3 q x))%Z ->
 (Z.of_nat (j+trainMass (S (S x))+14+b+trainMass (S (S p))+10)<=p4 y)%Z.
Proof.
 intros z y Scale Far J B.
 assert (D:q+4<=y /\ S (S x)+4<=y /\ S (S p)+4<=y /\ z3 q x+4<=y /\ 5<=y).
 { unfold y,z,sizeD,z3,scales3,far_scale in *. lia. }
 assert (E:forall k,k+4<=y -> (256*p4 k<=p4 y)%Z).
 { intros k L. pose proof (compare_p4 _ _ L). rewrite p4plus in H.
   change (p4 4) with 256%Z in H. lia. }
 pose proof (E q ltac:(lia)). pose proof (E (S (S x)) ltac:(lia)).
 pose proof (E (S (S p)) ltac:(lia)). pose proof (E (z3 q x) ltac:(lia)).
 pose proof (mass_formula (S (S x))). pose proof (mass_formula (S (S p))).
 pose proof (lin3e38_lvk.p4_lin y ltac:(lia)) as Hlin. rewrite <-p4_eq in Hlin.
 unfold scales3,far_scale in *. lia.
Qed.
Lemma paid_return q e p b I j l dst :
 scales3 q (e-2) -> lin3e233_middle.middle q I ->
 far_scale (sizeD q (e-2)) p -> (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 (Z.of_nat j<=8*p4 q)%Z -> b mod 4=1 -> paid_out lin3e402_finish.outcome q e p I b j l dst ->
 let y:=p+S (sizeD q (e-2)) in
 exists X, dst=exit4 (S y) l X 0 0inf /\ 3<=X /\
 (p4 (S (S y))<=Z.of_nat X-2 /\ Z.of_nat X<=16*p4 (S y))%Z.
Proof.
 intros Scale Middle Far Top J One H y.
 pose proof (enough_train q e I b p Scale Middle Far Top) as E.
 assert (M:bres (valueD (e-2) I-Z.of_nat b)=1).
 { unfold bres,valueD. pose proof (Nat.div_mod b 4 ltac:(lia)). lia. }
 unfold paid_out in H. cbv zeta in H. rewrite One in H.
 destruct (train_bounds _ _ _ _ _ _ Far E M (paid_ceiling _ _ _ _ _ Scale Far J Top) H) as (X & Eq & Price).
 exists X. split.
 - fold y in Eq. rewrite Eq. unfold died,exit4,lin3w_wipe.CHr,lin3e197_span.behind.
   replace (S y-1) with y by lia. replace (6*Lp y+2) with (S (S (6*Lp y))) by lia. reflexivity.
 - fold y in Price. split;[pose proof (four_pos (S (S y)));lia|exact Price].
Qed.
End lin3e620_ceil.

Module lin3e620_zero.
Import lin3e213_train lin3e214_end lin3e233_mark lin3e233_train lin3e366_train lin3e401_scale lin3e93_sweep lin3e107_cfold lin3e609_death
 lin3e401_first lin3e620_ceil.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma zero_upper z p I B :
 enoughV z p I -> Z.of_nat B<=p4 (p+S z) ->
 zeroToken z p I B<=128*p4 (p+S z).
Proof.
 intros (_ & _ & H) C.
 pose proof (four_pos (S (S p))). pose proof (four_pos p). pose proof (four_pos (S z)).
 assert (D:p4 p*(16*I+32)<=p4 p*(48*p4 (S z))) by (apply Z.mul_le_mono_nonneg_l;lia).
 unfold zeroToken. replace (S (z+p+2)) with (S (S (p+S z))) by lia.
 replace (p4 p*(48*p4 (S z))) with (48*p4 (p+S z)) in D by (rewrite p4plus;ring).
 pose proof (four_pos (p+S z)). rewrite (fourS (S (p+S z))),(fourS (p+S z)). lia.
Qed.
Lemma price_zero q e p b I j W n g :
 let z:=sizeD q (e-2) in let y:=(p+S z)%nat in
 scales3 q (e-2) -> far_scale z p ->
 Z.of_nat j<=8*p4 q -> Z.of_nat b<=p4 (z3 q (e-2)) ->
 enoughV z p I ->
 Z.of_nat n+Z.of_nat (cl KV [0%nat] W)+Z.of_nat g=
 Z.of_nat (j+trainMass (S (S (e-2)))+14)+Z.of_nat b ->
 zeroToken z p I (n+cl KV [0%nat] W+N.to_nat (N.of_nat g))<=128*p4 y.
Proof.
 intros z y Scale Size Cap Top E L.
 pose proof (paid_ceiling _ _ _ _ _ Scale Size Cap Top) as D.
 fold z y in D. apply zero_upper;[exact E|]. rewrite Nat2N.id. unfold y,z in *. rewrite !Nat2Z.inj_add in *. lia.
Qed.
End lin3e620_zero.

Module lin3e84_i2.
Import List lin3r_rules lin3e52_e2 lin3e57_fun lin3e74_rec lin3e84_seq.
Lemma K2_eq : pinchK 0 = e2_K.
Proof. rewrite (pinchK_odd 0 eq_refl), seq0_eq. apply lN_eqb_true. vm_cast_no_check (eq_refl true). Qed.
Local Open Scope N_scope.
End lin3e84_i2.

Module lin3e612_bound.
Import lin3e107_frzv lin3e107_sweep lin3e123_tg lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition cost1 q := (4*(mvn (2*q) q+1)+12*q)%nat.
Lemma mvn_margin q p : (64<=p)%nat -> (q<=3*(S p))%nat ->
 2*Z.of_nat (cost1 q)+64*Z.of_nat q+200<=p4 p.
Proof.
 intros P Q. pose proof (pow4_grow p P) as B.
 assert (X: (Z.of_nat q+1)^4<=(3*(Z.of_nat p+2))^4)
  by (apply Z.pow_le_mono_l;lia).
 unfold cost1. rewrite Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_add,<-mvn_Z,Nat2Z.inj_mul.
 unfold mvnZ. change (Z.of_nat 4) with 4. change (Z.of_nat 2) with 2.
 change (Z.of_nat 12) with 12. change (Z.of_nat 1) with 1.
 change (2^43) with 8796093022208 in B.
 ring_simplify in B. ring_simplify in X. ring_simplify. clear - P B X;nia.
Qed.
End lin3e612_bound.

Module lin3e612_core.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e82_word lin3e90_dig lin3e138_life1 lin3e612_walk.
Local Open Scope nat_scope.
Section FrzV.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Lemma wake_touch_one D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S1] *> [S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehind1 p' g r).
Proof. intro HS. apply (touch_walk _ _ _ _ _ _ HS). rewrite stkL_stk. exact (child_walk p' Y Hp EY N g HN (1 :: rev K3) l (3 + n) r ltac:(discriminate)). Qed.
End FrzV.
End lin3e612_core.

Module lin3e612_contact.
Import lin3r_rules lin3e51_blife lin3r_round lin3k_phi lin3b1_jump lin3e82_word lin3e51_wakef lin3e51_vbf lin3e93_sweep.
Local Open Scope nat_scope.
Definition waiting q p I :=
 ((-I-1+4*p4 q)/2-Z.of_nat (6*Lp p-3))%Z.
Lemma rear_split_one p : 2<=p ->
 exists Y N, Tp::T1::Y=enc (phiO p (2*Lp p-2)) /\
 fzr (S p)=T0::T1::Y /\ N+rl (Tp::T1::Y)=8*Lp p+4*p+9.
Proof.
 intro P. destruct (fzr_split (S p) ltac:(lia)) as (Y & A & E).
 replace (S p-1) with p in A by lia.
 exists Y,(8*Lp p+4*p+9-rl (Tp::T1::Y)). split;[exact A|]. split;[exact E|].
 pose proof (clO_le p (2*Lp p-2)). pose proof (lin3e51_blife.Lp_ge p).
 unfold clO in *. rewrite A. lia.
Qed.
End lin3e612_contact.

Module lin3e621_turn.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_word lin3e107_frzv lin3e138_life1 lin3e612_core.
Local Open Scope nat_scope.
Section FrzV.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Theorem count_frozen h X : h <= 1 -> X <> [] -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mvn (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mvn (2 * length X) (length X) + 1) + 12 * length X + 3 <= 6 * Lp p' ->
  exists Z k c, k<=6*Lp p' /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - 1) - 1 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mvn (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^1 *> lin3e107_frzv.fzV Y ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehind1 p' g r).
Proof. exact (frozen_V_law_hdN (6 * Lp p') Y (fun r => [S1] *> [S0]^^(N + g) *> r) (fun r => fbehind1 p' g r) (wake_touch_one p' Y Hp EY N g HN) h X). Qed.
End FrzV.
End lin3e621_turn.

Module lin3e621_contact.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e138_life1 lin3e136_gap lin3e82_word lin3e107_cfold lin3e51_wakef lin3e213_train lin3e401_scale
 lin3e401_first lin3e44_reach lin3e93_sweep lin3e612_bound lin3e612_contact lin3e621_turn lin3e88_pure.
Local Open Scope nat_scope.
Theorem sized_one q p I W G l n :
 64<=p -> far_scale q (S p) -> enoughV q (S p) I -> bres I=1 ->
 Rep (KV,[0],q,I) W G ->
 exists T U m, Rep (KE,[],q,waiting q p I) T U /\
 m+cl KE [] T+N.to_nat U<=n+cl KV [0] W+N.to_nat G+24*Lp p+9*q+8 /\
 cfgS (KV,[0],q,I) W l n ([S0]^^(N.to_nat G) *> fzB (S p) ([S1] *> 0inf)) -[tm]->*
 cfgS (KE,[],q,waiting q p I) T l m ([S0]^^(N.to_nat U) *> fbehind1 p 0 0inf).
Proof.
 intros P (_ & Q & D) (_ & Low & High) M R.
 pose proof (mvn_margin q p P Q) as Z0.
 pose proof (p4_Lp p) as LP. rewrite fourS in LP.
 rewrite (fourS (S (S p))),(fourS (S p)),(fourS p) in Low,High.
 rewrite (fourS q) in High.
 assert (V:lval [0] q I=(I+1)%Z).
 { unfold lval. rewrite M. change (hv [0]) with 0%Z. lia. }
 destruct (landingC KV [0] q I W G R ltac:(lia)) as (X & NE & L & E & T & Path).
 rewrite M in E,Path.
 destruct (rear_split_one p ltac:(lia)) as (Y & N & F & Eq & J).
 unfold cost1 in Z0.
 destruct (count_frozen p Y ltac:(lia) F N 0 J 0 X ltac:(lia) NE ltac:(lia)
    ltac:(rewrite L,<-p4_eq;lia) ltac:(rewrite L;lia))
    as (Z1 & k & c & Bound & _ & _ & H & A & B & Run).
 rewrite L in H,A,B. rewrite <-p4_eq in A.
 specialize (Run l).
 destruct (Path l n (fzB (S p) ([S1] *> 0inf))) as (a & Step & Paid).
 specialize (Run a 0inf). rewrite lin3e44_reach.zeros_blank in Run.
 exists Z1,(N.of_nat (6*Lp p-3-c)),(3*k+a). split.
 - unfold Rep. split;[intro K;rewrite K in H;cbn in H;lia|].
   split;[exact H|]. split;[reflexivity|]. unfold waiting. lia.
 - split.
   + rewrite Nat2N.id,cl_P by (try discriminate;reflexivity).
     change (hc []) with 0. change (tlen (kT KE)) with 0.
     pose proof (lin3e88_pure.cellsW_le Z1). lia.
   + rewrite Nat2N.id. eapply evstep_trans;[exact Step|].
   unfold fzB. rewrite Eq. exact Run.
Qed.
End lin3e621_contact.

Module lin3e608_fold.
Import lin3e476_step lin3e93_sweep lin3e96_ind lin3e107_cfold.
Local Open Scope nat_scope.
Definition counted m s W G n obj :=
 cfgS s W (Lpin m) n ([S0]^^(N.to_nat G) *> obj 0inf).
Definition mass s W G n len := n+clS s W+N.to_nat G+len.
End lin3e608_fold.

Module lin3e618_counter.
Import lin3e93_sweep lin3e107_cfold lin3e111_conv lin3e17_any lin3e82_word.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma counter_bound s W G (n:nat) obj len k Hd q I :
 Rep s W G -> StepOKC s obj len (k,Hd,q,I) ->
 (I<=p4 (S q))%Z.
Proof.
 intros R X. destruct (X W G R 0inf n 0inf) as (Y & D & a & (_ & Len & _ & Val) & _).
 pose proof (Ew_ub Y) as B. unfold Eh in Val. rewrite Len,<-p4_eq in Val,B.
 assert (H:(0<=hv Hd)%Z) by (destruct Hd as [|h [|j tl]];cbn [hv];lia).
 pose proof (Z.mul_nonneg_nonneg _ _ H (Z.lt_le_incl _ _ (p4_pos (S q)))). lia.
Qed.
End lin3e618_counter.

Module lin3e621_fund.
Import lin3e213_train lin3k_phi lin3e136_gap lin3e17_val lin3e107_cfold lin3e138_frz1c lin3e51_sweepv lin3e611_train lin3e93_sweep lin3e216_room
 lin3e609_zero lin3e107_cons lin3e618_counter lin3e38_lvk lin3e98_frz0 lin3e609_value lin3e88_pure.
Local Open Scope nat_scope.
Lemma risk_limit p q :
 10<=p -> 10<=q ->
 (Z.of_nat (24*Lp p+9*q+8)<=64*p4 (p+q) /\
 Z.of_nat (trainMass p+15)<=64*p4 (p+q) /\
 Z.of_nat (length (fz1L p (Nfz p+0)))<=64*p4 (p+q))%Z.
Proof.
 intros P Q.
 pose proof (compare_p4 p (p+q) ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin (p+q) ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (p4_Lp p) as W. rewrite fourS in W.
 pose proof (mass_formula p).
 pose proof (frz_room0 p).
 assert (K:length (fz1L p 0)<=9*p+18).
 { rewrite zero_length by lia.
   destruct (rearBlock_facts p ltac:(lia)) as (_ & V & _).
   pose proof (lin3e88_pure.cellsW_le (rearBlock p)) as B. rewrite V in B. lia. }
 assert (F:length (fz1L p (Nfz p+0))=length (fz1L p 0)+Nfz p).
 { unfold fz1L. rewrite !length_app,!lin3e107_cons.len_p1. lia. }
 lia.
Qed.
Definition pricedWake q p s W G n :=
 (Z.of_nat (n+clS s W+N.to_nat G)<=128*p4 (p+q))%Z.
Lemma freeze_cap q p s W G n obj F v :
 10<=p -> 10<=q -> pricedWake q p s W G n ->
 Rep s W G -> StepOKC s obj (olen1 (OA (dtsN p) 0)) (KV,[],endSize q p,F) ->
 (Z.of_nat (S v)=Z.of_nat (n+clS s W+N.to_nat G+olen1 (OA (dtsN p) 0))+F-4*Z.of_nat (endSize q p))%Z ->
 (Z.of_nat v<=512*p4 (p+q))%Z.
Proof.
 intros P Q C R Step V.
 pose proof (counter_bound _ _ _ n _ _ _ _ _ _ R Step) as T.
 destruct (risk_limit _ _ P Q) as (_ & H & _).
 change (olen1 (OA (dtsN p) 0)) with (trainMass p+15) in V.
 unfold endSize in T. change (3+(p+q)) with (S (S (S (p+q)))) in T.
 rewrite !fourS in T. unfold pricedWake in C. lia.
Qed.
End lin3e621_fund.

Module lin3e624_price.
Import List lin3e213_train lin3e116_abs lin3e233_middle lin3e402_band lin3e292_room lin3e292_choose lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition vLimit (o:bool) := if o then 2 else 3.
Definition vBill o q p I := trv (widthAt o p) (creditAt o q p I).
Lemma v_credit o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 let w:=widthAt o p in let t:=creditAt o q p I in
 p4 w<=t /\ t+8*p4 w<=vLimit o*p4 (S q).
Proof.
 intros A M w t. destruct (ranges _ _ _ A M) as (_ & B & C & D & E & _ & L & H).
 unfold t,w,vLimit,creditAt,widthAt. destruct o;rewrite !fourS;lia.
Qed.
Theorem v_bill o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 let w:=widthAt o p in let t:=vBill o q p I in let y:=heightAt o q p in
 4*p4 w<=t /\ t+4*p4 w<=vLimit o*p4 y.
Proof.
 intros A M w t y. destruct (v_credit o q p I A M) as (L & U).
 refine (scaled_interval (S q) w _ _ _ L U). unfold w,widthAt. destruct o;destruct A;lia.
Qed.
End lin3e624_price.

Module lin3e624_even.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e82_word lin3e107_frzv lin3e133_vlife lin3b1_jump lin3e107_cons lin3s3_vdesc lin3e52_even.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition vPairL p Y x : list sym :=
 [S1]^^7 ++ flat (T1::T0::T1::Y) ++ tc (vT2 p) ++ [S0]^^x.
Lemma vPair_L p Y x r : fzW2 p Y ([S0]^^x *> r) = vPairL p Y x *> r.
Proof. unfold fzW2,lin3e107_frzv.fzV,vPairL. rewrite rs_flat,!Str_app_assoc. reflexivity. Qed.
Lemma vPair_len p Y g : 2<=p -> Tp::T1::Y=XV p (2*Lp p-2) ->
 length (vPairL p Y (NV2 p+g))=8*Lp p+4*p+18+g.
Proof.
 intros P H. unfold vPairL. rewrite !length_app,!len_p1,flat_len.
 pose proof (NV2_closed p P) as E. unfold clV,vT2 in *. rewrite <-H in E.
 unfold tlen in E. cbn [rl rtl] in *. lia.
Qed.
End lin3e624_even.

Module lin3e624_run.
Import Individual62 ES_v3 lin3r_rules lin3k_phi List Arith Lia NArith ZArith Bool lin3e107_cfold lin3e17_val lin3e233_word lin3e233_middle lin3e292_room
 lin3e292_odd lin3e292_even lin3e292_train lin3e136_fs lin3e292_choose lin3e402_finish lin3e126_dv lin3e133_foldv lin3e133_vlife lin3e52_even lin3e624_price
 lin3e624_even lin3e240_wake lin3e133_vcell lin3e116_abs lin3e213_train lin3e93_sweep ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition vSize o p := 8*Lp (widthAt o p)+4*p+18.
Definition vPad (o:bool) p := if o then NV (S p)+0 else NV2 p+0.
Lemma ice_contact q p I :
 let o:=parity I in let w:=widthAt o p in
 separation q p -> lin3e233_middle.middle q I ->
 before_word (firstOdd q I)
   (fun r=>lin3e52_even.fzV (S (S p)) ([S0]^^(vPad o p) *> r)) (vSize o p)
   (fbehindV w 0) (length (fbVL w 0)) (lane o (S q) (creditAt o q p I)).
Proof.
 intros o w A M W G R l n r. pose proof (proj1 A) as P.
 unfold w,o,parity. destruct (Nat.even (bres I)) eqn:C.
 - destruct (fzV_fzW2 p ltac:(lia)) as (Y & EY & EZ).
   rewrite EZ. cbn [negb]. replace (vSize false p) with (length (vPairL p Y (NV2 p+0)))
     by (rewrite vPair_len by (lia || exact EY);unfold vSize;cbn [widthAt];lia).
   exact (wakes_even q p I Y _ _ _ _ (wake_touchV p Y ltac:(lia) EY 0)
     (vPair_L _ _ _) (fbehindV_L _ _) A M C W G R l n r).
 - destruct (fzV_fzW (S p) ltac:(lia)) as (Y & EY & EZ).
   rewrite EZ. cbn [negb]. replace (vSize true p) with (length (fzWL (S p) Y (NV (S p)+0)))
     by (rewrite fzWL_len by (lia || exact EY);unfold vSize;cbn [widthAt];lia).
   exact (dies_odd q p I Y _ _ _ _ (v_dies (S p) Y ltac:(lia) EY 0)
     (fzW_L _ _ _) (fbehindV_L (S p) 0) A M C W G R l n r).
Qed.
Theorem v_sweep q p I W G l n :
 let o:=parity I in let s:=firstOdd q I in
 separation q p -> lin3e233_middle.middle q I -> Rep s W G ->
 exists dst,cfgS s W l n ([S0]^^(N.to_nat G) *> lin3e52_even.fzV (S (S p)) 0inf) -[tm]->+ dst /\
 outcome o (heightAt o q p) (vBill o q p I) l (n+clS s W+N.to_nat G+vSize o p-10) dst.
Proof.
 intros o s A M R.
 destruct (ice_contact _ _ _ A M W G R l n 0inf) as (X & U & m & P & Run & Eq).
 unfold fbehindV in Run. rewrite !zinf in Run. rewrite fbVL_len in Eq.
 destruct (train_ready o _ _ _ A M) as (H & L & B).
 pose proof (vtrainC_ok _ _ _ (train_after o _ _ _ H L B)) as T. rewrite dts_dtsN in T.
 destruct (T X U P l m (Dv *> 0inf)) as (Z & V & j & J & Move & Cost).
 set (w:=widthAt o p) in *.
 assert (D:10<=w /\ q<=3*w) by (unfold w,widthAt;destruct o;destruct A;lia).
 assert (B2:bres (vBill o q p I)=2)
   by (unfold vBill;fold w;destruct w;[lia|apply bres_trv]).
 destruct (v_bill o _ _ _ A M) as (Low & High).
 assert (Bound:(4*p4 w<=vBill o q p I /\
   vBill o q p I+4*p4 w<=(if o then 2 else 4)*p4 (w+S q))%Z).
 { split;[exact Low|]. unfold heightAt,vLimit in High. fold w in High.
   pose proof (four_pos (w+S q)). destruct o;lia. }
 destruct (finish_lane q w o _ Z V l j (proj1 D) (proj2 D) B2 Bound J) as (dst & Path & Out).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ (evstep_trans _ _ _ _ Run Move) Path)|].
 unfold vBill,heightAt in Out. fold w in Out. rewrite Cost in Out. fold o s w in Eq.
 replace (n+clS s W+N.to_nat G+vSize o p-10) with
   (m+clS (lane o (S q) (creditAt o q p I)) X+N.to_nat U+tlenN (dtsN w)) by lia.
 exact Out.
Qed.
End lin3e624_run.

Module lin3f17_item.
Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e108_l1 lin3e111_int lin3e111_marg lin3e123_tg lin3e331_unit lin3e525_tick
 lin3e707_cost lin3e707_train lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
Section Row.
Variables (mg:Z) (kk:kd) (hh:nat).
Hypothesis R1:(1<=mg)%Z.
Hypothesis Jv:kk<>KV.
Definition creditG P q b := margin mg (p4 P) kk hh q b.
Lemma high_first P q {b} s :
 128<=P -> 64<=q<=limit P -> creditG P q b s ->
 exists a,vmk s (sixGap P)=Some a /\ creditG P (S q) 2 a.
Proof.
 intros L Q F.
 assert (G:ranged P (sixGap P)).
 { unfold sixGap. split;[|exact (proj2 (six_bound P P (le_n _)))].
   rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L P) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (big_price P L). lia. }
 destruct (scale_marker mg P kk hh q b s _ ltac:(lia) L Q Jv F G)
   as (a & E & V).
 unfold sixGap in V. rewrite six_res in V. exists a. exact (conj E V).
Qed.
Lemma high_series P p js :
 128<=P -> Forall (fun i=>p+i<=P) js ->
 forall q s,64<=q -> q+length js<=limit P -> creditG P q 2 s ->
 exists d,vtrain s (List.map (fun i=>(6*LpF (p+i))%N) js)=Some d /\
 creditG P (q+length js) 2 d.
Proof.
 intros L A. induction A as [|i js I F IH];intros q s Q C H;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s. auto.
 - destruct (six_bound _ _ I) as (Y & U).
   destruct (bank_marker mg (p4 P) kk hh q 2 s (6*LpF (p+i))%N ltac:(clear - R1;lia)
     (small_cost P q L ltac:(unfold limit in C;(clear - C;lia))) (big_price _ L) Q Jv H
     ltac:(unfold mkGc;destruct kk;try lia;congruence) U) as (a & E & B).
   rewrite six_res in B. cbn [List.map vtrain]. rewrite E.
   replace (q+S (length js)) with (S q+length js) by lia.
   exact (IH (S q) _ ltac:(lia) ltac:(lia) B).
Qed.
Lemma paid_train P q {b} s :
 128<=P -> 64<=q -> q+P+1<=limit P -> creditG P q b s ->
 exists d,vtrain s (sixGap P::dtsN P)=Some d /\ creditG P (q+P+1) 2 d.
Proof.
 intros L Q U H. destruct (high_first P q s L ltac:(lia) H) as (a & E & D).
 cbn [vtrain]. rewrite E. replace (q+P+1) with (S q+P) by lia.
 exact (scale_six mg P kk hh P ltac:(lia) L Jv
    (le_n _) (S q) a ltac:(lia) ltac:(lia) D).
Qed.
Lemma splice_read P p q s g :
 128<=P -> p<=P -> 64<=q -> q+2<=limit P -> creditG P q 2 s ->
 (4<=Z.of_N g)%Z -> (Z.of_N g<=64*p4 P)%Z -> (BQ (S q)<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s [g;sixGap p]=Some d /\ creditG P (q+2) 2 d.
Proof.
 intros L J Q U F G4 B G.
 destruct (bank_marker mg (p4 P) kk hh q 2 s g ltac:(lia)
    (small_cost P q L ltac:(unfold limit in U;lia)) (big_price _ L) Q Jv
    F ltac:(unfold mkGc;destruct kk;try lia;congruence) B) as (a & E & V).
 assert (C:(mkGc kk (rN g) (S q)<=Z.of_N (sixGap p))%Z).
 { pose proof (proj1 (six_bound p P J)) as Y6. unfold sixGap in *. unfold mkGc. destruct kk,(rN g) as [|[|[|[|[|b]]]]];try (clear - G Y6;lia);congruence. }
 destruct (bank_marker mg (p4 P) kk hh (S q) _ a _ ltac:(lia)
    (small_cost P (S q) L ltac:(unfold limit in U;lia)) (big_price _ L) ltac:(lia)
    Jv V C (proj2 (six_bound p P J))) as (d & W & H).
 unfold sixGap in H. rewrite six_res in H. exists d. cbn [vtrain]. rewrite E,W.
 replace (q+2) with (S (S q)) by lia. auto.
Qed.
Theorem lean_train P p q {b} s t :
 let j:=P-p-1 in
 128<=P -> 1<=p<P -> 64<=q -> q+P+2<=limit P -> creditG P q b s ->
 (4<=Z.of_N (t-2)%N)%Z -> (Z.of_N (t-2)%N<=64*p4 P)%Z -> (BQ (S (S q+j))<=Z.of_N (sixGap p))%Z ->
 exists d,vtrain s ((sixGap P::leanGs p j t)++dtsN p)=Some d /\ creditG P (q+P+2) 2 d.
Proof.
 intros j L J Q U F G4 B G.
 destruct (high_first P q s L ltac:(lia) F) as (a & E & D).
 assert (H:Forall (fun i=>p+i<=P) (rev (seq 1 j))).
 { apply Forall_forall. intros i I. apply in_rev in I. apply in_seq in I. unfold j in *. lia. }
 assert (A:length (rev (seq 1 j))=j) by now rewrite length_rev,length_seq.
 destruct (high_series P p _ L H (S q) a ltac:(lia) ltac:(unfold j in *;lia) D)
   as (b0 & X & Y). rewrite A in Y.
 destruct (splice_read P p (S q+j) b0 (t-2)%N L ltac:(clear - J;lia) ltac:(clear - G4 J Q j;lia)
   ltac:(unfold j in *;(clear - G4 J L U;lia)) Y G4 B G) as (c & Z0 & R).
 destruct (scale_six mg P kk hh p ltac:(lia) L Jv ltac:(lia)
   (S q+j+2) c ltac:(lia) ltac:(unfold j in *;lia) R) as (d & M & N0).
 exists d. split.
 - rewrite lean_fast. unfold fast_lean. cbn [app vtrain]. rewrite E,<-app_assoc,vtrain_app,X.
   rewrite vtrain_app. unfold sixGap in Z0. rewrite Z0. exact M.
 - replace (q+P+2) with (S q+j+2+p) by (unfold j;lia). exact N0.
Qed.
End Row.
End lin3f17_item.

Module lin3e727_six.
Import lin3e714_reserve lin3e93_sweep.
Local Open Scope nat_scope.
Definition initialK (f:bool) := if f then K1 else KE.
Definition initialH (f:bool) := if f then 0 else 1.
Definition funding r f P q b := margin r (p4 P) (initialK f) (initialH f) q b.
End lin3e727_six.

Module lin3e740_train.
Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e111_marg lin3e123_tg lin3e707_cost lin3e714_reserve lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Definition trainRoom P q p :=
 128<=p /\ p+2<=P /\ 64<=q /\ q+p+5<=limit p.
Lemma far_units r P kk hh q p b s :
 (1<=r)%Z -> trainRoom P q p -> kk<>KV -> margin r (p4 P) kk hh q b s ->
 exists a,vtrain s (dtsN (S (S p)))=Some a /\ margin r (p4 P) kk hh (q+p+2) 2 a.
Proof.
 intros Pos (L & D & Q & U) J H.
 assert (R:(BQ q<=Z.of_N (6*LpF (S p)))%Z).
 { rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L (S p)) as E. rewrite <-p4_eq,!p4S' in E.
   pose proof (small_cost p q L ltac:(unfold limit in U;lia)). pose proof (big_price p L). lia. }
 replace (q+p+2) with (q+S (S p)) by lia. apply (pay_train r P kk hh q b s (S (S p)));auto;try lia. cbn [Nat.sub].
 pose proof (BQ_ge q). unfold mkGc. destruct kk,b as [|[|[|[|[|b]]]]];try lia;congruence.
Qed.
End lin3e740_train.

Module lin3e740_end.
Import lin3e105_skel lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e126_foldz lin3e131_foldw lin3e136_foldv lin3e233_pass
 lin3e740_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Definition finishPay P := Z.to_nat (p4 P).
Definition finalItems P p := [VW (WO (ZO (lastObj p (finishPay P))))].
Theorem far_train3 r P hh q p b s :
 (1<=r)%Z -> trainRoom P q p -> margin r (p4 P) KE hh q b s ->
 exists a,vsweepV s (finalItems P p)=Some a /\
  margin r (p4 P) KV hh (q+p+5) (rN (N.of_nat (finishPay P))) a.
Proof.
 intros Pos Room H. destruct (far_units r P KE hh q p b s Pos Room ltac:(discriminate) H) as (u & T & F).
 destruct Room as (L & D & Q & U).
 assert (Y:q+p+5<=limit P).
 { unfold limit in *. rewrite Nat.pow_2_r in U|-*. nia. }
 pose proof (big_price P ltac:(lia)) as B.
 assert (E:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 pose proof (small_cost P (q+p+2) ltac:(lia) ltac:(unfold limit in Y;lia)) as C.
 destruct (bank_end r (p4 P) KE hh (q+p+2) u (N.of_nat (finishPay P)) KV hh (3+(q+p+2))
   Pos C B ltac:(lia) ltac:(discriminate) F ltac:(lia) ltac:(lia) eq_refl) as (d & O & G).
 exists d. split;[|replace (q+p+5) with (3+(q+p+2)) by lia;exact G].
 change (match vobj s (lastObj p (finishPay P)) with |Some x=>Some x |None=>None end=Some d).
 cbn [lastObj vobj]. rewrite T,O. reflexivity.
Qed.
End lin3e740_end.

Module lin3e739_pay.
Import lin3e20_zone lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Definition looseBand P g := (p4 P<=Z.of_N g<=p4 (PEof P))%Z.
End lin3e739_pay.

Module lin3e723_word.
Import lin3b1_jump lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e39_sz lin3e51_vbf lin3e51_wakef lin3e98_real lin3e111_marg lin3e123_tg lin3e707_train
 lin3e714_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma cell_shift p :
 1<=p -> kapG 1 (S p)=N.of_nat (S p) -> kapG 2 p=N.of_nat p.
Proof.
 intros L H. pose proof (LpN_lin p).
 change (kapG 1 (1+p)=N.of_nat (S p)) in H.
 rewrite kapG_split in H by lia.
 change (1+kapG 2 p=N.of_nat (S p))%N in H. lia.
Qed.
Theorem child_length P : ChSz P -> fzOK (2*P+3).
Proof.
 intro H. set (p:=2*P+3).
 assert (A:1<=p) by (unfold p;lia).
 assert (E:kapG 1 (S p)=N.of_nat (S p)).
 { replace (S p) with (2*P+4) by (unfold p;lia). exact (proj1 (proj2 (proj2 H))). }
 pose proof (cell_shift p A E) as B. pose proof (LpN_lin p) as D. rewrite LpN_eq in D.
 pose proof (fz_cells p ltac:(lia)) as V. unfold fzOK. rewrite fzcl_eq. lia.
Qed.
Lemma size_check P g :
 ChSz P -> (bneedV (2*P+3)<=g)%N -> bchkV (2*P+3) g=true.
Proof.
 intros H U. unfold bchkV. rewrite (child_length _ H).
 rewrite Nat.eqb_refl,(proj2 (Nat.leb_le 3 (2*P+3)) ltac:(lia)),(proj2 (N.leb_le _ _) U). reflexivity.
Qed.
Lemma room_frozen P A :
 128<=P -> 2*P+2<=A -> (p4 (2*P+1)<=frzroom KV (2*P+3)<=64*p4 A)%Z.
Proof.
 intros H HA. unfold frzroom. cbn [isV]. replace (2*P+3-1) with (2*P+2) by lia.
 split.
 - rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L (2*P+2)).
   assert (p4 (2*P+1)<=4^Z.of_nat (S (2*P+2)))%Z by (rewrite p4_eq;apply Z.pow_le_mono_r;lia).
   pose proof (big_price (2*P+1) ltac:(lia)). lia.
 - pose proof (proj2 (six_bound (2*P+2) A HA)) as B.
   rewrite LpF_eq in B. exact B.
Qed.
End lin3e723_word.

Module lin3e723_intro.
Import lin3e20_zone lin3e51_vbf lin3e105_skel lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Definition frozenCost P := bneedV (2*P+3).
Definition priceB P g :=
 (p4 (Pnx P)<=Z.of_N g-Z.of_N (frozenCost P)<=64*p4 (Pnx P))%Z.
Definition residueB P g := rN (g-frozenCost P)%N.
End lin3e723_intro.

Module lin3e741_train.
Import lin3e0_fastphi lin3e17_val lin3e51_sweepv lin3e105_skel lin3e107_sweep lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e740_end
 lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Definition lastTrain P p := OT (dtsN (S p)) (N.of_nat (finishPay P)).
Lemma train_after r P h q p s :
 (1<=r)%Z -> 128<=P -> p<=P -> 64<=q -> q+p+3<=limit P -> margin r (p4 P) KE h q 4 s ->
 exists d,vobjX s (lastTrain P p)=Some d /\ margin r (p4 P) K1 h (q+p+3) (rN (N.of_nat (finishPay P))) d.
Proof.
 intros R L LP Q Y F. destruct (pay_train r P KE h q 4 s (S p) R L ltac:(discriminate) ltac:(lia) Q (N2Z.is_nonneg _) F) as (u & E & Next).
 pose proof (big_price P L) as B. pose proof (small_cost P (q+S p) L ltac:(unfold limit in Y;lia)) as C. assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (end_KE r (p4 P) h (q+S p) u (N.of_nat (finishPay P)) R B ltac:(lia) ltac:(lia) Next) as (d & O & Good).
 exists d. split;[cbn [lastTrain vobjX vobj];rewrite E;exact O|]. replace (q+p+3) with (q+S p+2) by lia. exact Good.
Qed.
End lin3e741_train.

Module lin3e757_bound.
Import lin3e93_sweep lin3e107_cfold lin3e213_train lin3e216_room.
Local Open Scope nat_scope.
Local Opaque p4.
Definition span s W G a := a+clS s W+N.to_nat G.

(* The original span and the suffix length leave room for two units
   of register value and one unit of level offset. *)
Lemma total_room P e a len q :
 P+8<=e -> q+5<=e -> (Z.of_nat a<=p4 (e-5))%Z -> (Z.of_nat len<=6*p4 P)%Z ->
 (Z.of_nat (a+len)+3*p4 (S q)<=p4 (e-3))%Z.
Proof.
 intros E Q A B.
 pose proof (compare_p4 (S (S (S P))) (e-5) ltac:(lia)) as X.
 pose proof (compare_p4 (S q) (e-4) ltac:(lia)) as Y.
 rewrite !fourS in X. replace (e-4) with (S (e-5)) in Y by lia. rewrite !fourS in Y.
 replace (e-3) with (S (S (e-5))) by lia. rewrite !fourS. lia.
Qed.
End lin3e757_bound.

Module lin3h102_exit.
Import lin3r_rules lin3r_round lin3e82_word lin3e107_cfold lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e394_cross lin3e116_abs
 lin3e401_first lin3e401_through lin3e401_scale lin3e126_foldz lin3e136_fs lin3e402_end lin3e402_band lin3e292_end lin3e402_finish lin3e214_end lin3e403_walk
 lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition iceOut (one:bool) y (t:Z) l B dst :=
 exists X, if one then
   dst=lin3w_wipe.CHr l [] (repeat Tp X) (lin3e52_even.fzV (3+y) 0inf) /\
   (Z.of_nat X=Z.of_nat (B+14)+64*t+152-4*Z.of_nat (3+y))%Z
 else
   dst=died (S y) l X /\
   (Z.of_nat X=Z.of_nat (B+14)+16*t+16+p4 (S (2+y))-4*Z.of_nat (2+y)-4)%Z.
Theorem finish_ice : far_end lin3e50_btrain.Db iceOut.
Proof.
 intros q p I W G l n y t s (P & Q & _) E R.
 pose proof (proj1 (train_band _ _ _ P E)) as Low. fold t in Low.
 assert (M:bres t=2) by (unfold t;destruct p;[lia|apply bres_trv]).
 destruct (finish_guard (Nat.eqb (bres I) 1) (branchH I) y t M
    ltac:(pose proof (scale_square p P);unfold y;nia)) as (Test & Bound).
 unfold s,outV,branchK,branchH in R,Test |- *. fold y t in R |- *.
 destruct (Nat.eqb (bres I) 1).
 - destruct (freeze_V_blank _ _ _ (3+y) _ ltac:(lia)
     (vendC_ok _ _ _ _ Test) Bound W G R l [] n) as (X & Run & Price).
   eexists. split;[rewrite zinf in Run;exact Run|].
   exists X. split;[reflexivity|]. rewrite Price. cbn [length endc].
   change (length lin3e50_btrain.Db) with 14. unfold lin3e292_train.tag,exitValue. lia.
 - destruct (death_1_blank _ _ _ (2+y) _ ltac:(lia) 0
     (vendC_ok _ _ _ _ Test) ltac:(cbn [extent] in Bound;lia) W G R l n) as (X & Run & Price).
   eexists. split;[rewrite zinf in Run;exact Run|].
   exists X. split;[unfold died;replace (2+y-1) with (S y) by lia;reflexivity|].
   rewrite Price. change (length (endc false)) with 14. unfold lin3e292_train.tag,exitValue. lia.
Qed.
Theorem ice_exit q e p I b j l src :
 scales3 q (e-2) -> far_scale (sizeD q (e-2)) p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 lin3e233_middle.middle q I ->
 before_drop q (e-2) I j l b (lin3h84_ice.iceFar (S (S p))) src ->
 exists dst, src -[tm]->+ dst /\ paid_out iceOut q e p I b j l dst.
Proof.
 exact (far_exit q e p I b j l src _ _ finish_ice).
Qed.
End lin3h102_exit.

Module lin3e130_ind.
Import List Znumtheory Zpow_facts lin3e98_inst lin3e35_kap lin3e56_memo lin3e63_step lin3e72_ind lin3e36_res lin3e51_wakef lin3e109_cst lin3e93_sweep.
Local Open Scope Z_scope.
Definition sEA (m : nat) (Fb0 : N) : sst :=
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let V := VO m0 l Fb0 in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in
  (K1, [], S q, 4 * I + 28 - h).
End lin3e130_ind.

Module lin3e758_meter.
(* The meter of the metered routes: the cells passed so far, with the potential of the length law (lin3f79_pot.Law).  A step keeps it because it obeys that law. *)
Import lin3e107_cfold lin3e111_conv lin3e727_six lin3e757_bound lin3f79_pot lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Definition meter M s W G a : Prop := (Z.of_nat (span s W G a)+16*ivS s<=M+Phi s)%Z.
Lemma meter_start M s W G a : Rep s W G -> (Z.of_nat (span s W G a)<=M)%Z -> meter M s W G a.
Proof.
 intros V U. unfold meter. pose proof (phi_ge s) as P. destruct s as [[[k hd] q] I].
 destruct (rep_up _ _ _ _ _ _ V) as [_ B]. pose proof (p4_gt q). cbn [ivS szS] in *. lia.
Qed.
Lemma meter_move M s W G a t Y F v n :
 meter M s W G a -> Law s n t -> v+clS t Y+N.to_nat F=a+clS s W+N.to_nat G+n -> meter M t Y F v.
Proof. unfold meter,Law,span. intros H B E. rewrite E,Nat2Z.inj_add. lia. Qed.
Lemma funded_low b f P q r s : (1<=b)%Z -> funding b f P q r s -> szS s=q /\ (-4*p4 q<=ivS s)%Z.
Proof.
 intros B F. destruct (lin3xs6_rel.margin_window b (p4 P) (initialK f) (initialH f) q r s
   B ltac:(pose proof (p4_pos P);lia) F) as (hd & I & -> & _ & _ & Win & _).
 split;[reflexivity|]. cbn [ivS]. lia.
Qed.
End lin3e758_meter.

Module lin3e331_read.
Import List lin3b2_rle lin3e20_zone lin3e35_kap lin3e36_res lin3e92_inv lin3e83_law lin3e9_inv lin3e109_gh lin3e33_trunc lin3e26_step.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition lead ka nn t G :=
 map (fun j => Z.to_N (tokJ ka (i0K ka+(nn-2)) j - 2)) (seq 3 (t-1)) ++ [G].
Lemma lead_ok ka nn t G R : 3<=ka -> expOK (i0K ka+(nn-2)) (t+1) ->
 rrOf ka nn t G [] R = trailR (lead ka nn t G) (den R 0inf).
Proof.
 intros K E. unfold rrOf,lead. rewrite trailR_app,map_map. cbn [trailR lin3e33_trunc.runsT].
 f_equal. apply map_ext_in. intros j J. apply in_seq in J.
 cbv beta. unfold fB. pose proof (tok_div3 ka K (i0K ka+(nn-2)) j ltac:(lia)
   ltac:(unfold expOK in *;lia)). unfold PK in *. lia.
Qed.
End lin3e331_read.

Module lin3e332_append.
Import List lin3e36_res lin3e37_lean lin3e108_l1s.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma reset_G ka G ms : ms<>[] -> trlG ka G ms = L6K ka.
Proof.
 assert (A:forall l, trlG ka (L6K ka) l=L6K ka) by (induction l;auto).
 destruct ms; [contradiction|]. intros _. apply A.
Qed.
End lin3e332_append.

Module lin3e706_join.
Import List lin3r_rules lin3e96_ind lin3e9_inv lin3b2_rle lin3e331_read.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition incoming m t g R rr :=
 let k:=(S m+2)%nat in
 trailR (lin3e331_read.lead k (nnL m) t g) (den R rr).
End lin3e706_join.

Module lin3e734_frozen.
(* A frozen word of size 2P+3 read from KV (residue 1, head digit h) at the scale of any A >= 2P+2; the margin behind its train may be raised (Up) before the end. *)
Import lin3e20_zone lin3e39_sz lin3e51_vbf lin3e51_sweepv lin3e107_sweep lin3e707_cost lin3e714_reserve lin3e714_train lin3e723_word lin3e723_train
 lin3e723_intro lin3e0_fastphi lin3e35_hcr lin3e105_skel lin3e123_tg lin3e714_step lin3e734_hold lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Theorem word_V r r' P A h q s g : let w:=q+h-1+(2*P+2) in h<=1 ->
 (1<=r)%Z -> (1<=r')%Z -> ChSz P -> wideEnough P q -> 65<=q+h -> priceB P g -> 2*P+2<=A -> margin r (p4 A) KV h q 1 s ->
 (forall u,margin r (p4 A) KE (1-h) w 2 u -> margin r' (p4 (Pnx P)) KE (1-h) w 2 u) ->
 exists a,vobjX s (OB (2*P+3) g)=Some a /\ margin r' (p4 (Pnx P)) K1 (1-h) (w+2) (residueB P g) a.
Proof.
 intros w H1 R R' Word W Q1 Band HA H Up. destruct (upper_cost _ _ W) as ([_ U] & _). destruct W as (M & Q & D). fold (limit (2*P+1)) in D.
 assert (XY:pX s (2*P+3)=2*P+2 /\ bnX s (2*P+3)=frozenCost P).
 { destruct s as [[[j Hd] y] I]. destruct H as [(-> & _) _]. cbn [pX bnX kOf isV]. split;[lia|reflexivity]. }
 destruct XY as [X Y]. unfold priceB in Band.
 assert (Check:bchkV (2*P+3) g=true) by (apply size_check;[exact Word|unfold frozenCost in Band;lia]).
 pose proof (room_frozen P A M HA) as Rm. pose proof (small_cost (2*P+1) q ltac:(lia) ltac:(unfold limit in D;lia)) as B0.
 assert (Dw:w<=limit (2*P+1)) by (unfold w;lia).
 pose proof (small_cost (2*P+1) (q+h-1) ltac:(lia) ltac:(unfold w,limit in *;lia)) as B1. pose proof (small_cost (2*P+1) w ltac:(lia) Dw) as B2.
 destruct (frozen_KV r (p4 A) h q (2*P+3) s g R (big_price A ltac:(lia)) Q ltac:(lia) Check H) as (v & E & J).
 assert (J1:margin r (p4 A) KE (1-h) (q+h-1) 5 v) by (destruct h as [|[|h]];[| |lia];cbn [flipH Nat.eqb Nat.sub] in *;[rewrite Nat.add_0_r|rewrite Nat.add_sub];exact J).
 destruct (pay_train r A KE (1-h) (q+h-1) 5 v (2*P+2) R ltac:(lia) ltac:(discriminate) ltac:(lia) ltac:(lia)) as (u & V & G);[|exact J1|].
 { cbn [mkGc]. replace (2*P+2-1) with (2*P+1) by lia. rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L (2*P+1)) as E4. rewrite <-p4_eq,p4S' in E4. pose proof (big_price (2*P+1) ltac:(lia)). lia. }
 destruct (end_KE r' _ (1-h) w u (g-frozenCost P)%N R' (big_price (Pnx P) ltac:(unfold Pnx;lia)) ltac:(unfold w;lia) ltac:(lia) (Up u G)) as (a & Z0 & K).
 exists a. split;[cbn [vobjX];rewrite E,X,Y,V;exact Z0|exact K].
Qed.
End lin3e734_frozen.
