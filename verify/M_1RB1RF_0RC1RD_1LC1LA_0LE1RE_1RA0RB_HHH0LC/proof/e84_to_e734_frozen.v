(* 38 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen c6_to_z09_h2 d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb d27_to_s14_ffast e0_to_e0_fastphi e101_to_i18_meter e107_to_e472_return
 e111_conv_to_int e112_to_e216_room e126_to_e133_vlife e126_to_e402_gate e12_to_e12_place e131_to_f79_base e133_to_e240_wake e134_to_i06_rear
 e136_to_e608_balance e137_to_e293_walk e138_to_e612_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e201_to_e203_parent e206_to_e618_low e210_to_e690_price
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
 lin3c3_marker lin3e38_lvk.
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
 set (p:=e-2) in *. set (t:=chargeD q p).
 pose proof (enough_cross q e b A Paid) as U. fold p t in U.
 destruct (lin3e136_ev.after_step _ _ _ _ _ _ _ (b-t) (proj2 (crossD q p I A M))
   W N RepW l n r) as (X & G & m & R & _ & Run & Width).
 fold t in R,Run,Width. replace (valueD p I-Z.of_nat t-Z.of_nat (b-t))%Z with
   (valueD p I-Z.of_nat b)%Z in R by lia.
 eexists. split.
 - unfold trainE. replace (e-1) with (S p) by (unfold p in *;destruct A;lia).
   replace b with (t+(b-t)) at 1 by lia. rewrite lin3b1_jump.zeros_add. exact Run.
 - exists X,G,m. split;[exact R|]. split;[cbn [lin3e107_cfold.clS];lia|reflexivity].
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
 ls l [2;X] {{C}}> [S1;S0] *> [S0]^^(S (6*Lp y)) *> lin3e136_gap.last_train K1 y 0inf.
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
 pose proof (lin3e126_foldz.vendVC_ok s g _ F) as Step.
 destruct (death_blank _ _ _ (S y) _ ltac:(lia) K1 0 Step ltac:(rewrite Nat2Z.inj_0,Z.mul_0_l,Z.add_0_r;exact H) W G R l n)
   as (X & Run & Price). cbn [lin3e136_gap.tofs] in Price.
 cbn [map trainR] in Run. rewrite zinf in Run. replace (S y-1) with y in Run by lia.
 exists X. split;[exact Run|]. cbn [tlenN] in Price. lia.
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
 pose proof (lin3e126_foldz.vendVC_ok s g _ F) as Step.
 destruct (freeze_blank _ _ _ (S (S y)) _ ltac:(lia) KE Step H W G R l [] n)
   as (X & Run & Price).
 cbn [map trainR lin3e136_frz.freeze_tape isV] in Run. rewrite zinf in Run. replace (S (S y)-1) with (S y) in Run by lia.
 exists X. split;[exact Run|]. cbn [tlenN kT lin3e136_frz.freeze_count isV] in Price. lia.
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
Import lin3r_rules lin3e107_cfold lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e116_abs lin3e213_train lin3e401_first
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
 intros Finish Scale Size Top Mid (W & g & n & RepW & Bal & ->).
 set (x:=e-2) in *. set (z:=sizeD q x) in *.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E. fold x z in E.
 destruct (vtrainC_ok _ _ _ (through_far z p _ E) W _ RepW l n (marker *> 0inf))
   as (Y & h & v & RepY & Run & Count).
 rewrite dts_dtsN in Run. cbn [clS] in Bal.
 destruct (Finish _ _ _ Y h l v Size E RepY) as (dst & Move & Out).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Move)|].
 rewrite Count,crossed_residue in Out. unfold paid_out. fold x z.
 rewrite <-Bal.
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

Module lin3e605_split.
Import lin3r_rules lin3e476_step.
Local Open Scope nat_scope.
Definition farSize (bare:bool) u := if bare then u-1 else u-2.
End lin3e605_split.

Module lin3e611_train.
Import List lin3r_rules lin3k_phi lin3b1_jump lin3d28_dd lin3e17_val lin3e51_sweepv lin3e51_wakef
 lin3e82_word lin3e107_cfold lin3e116_abs lin3e138_life1 lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Definition endSize (q p:nat) := 3+(p+q).
Definition bare_frozen x a r := fzB x ([S1] *> [S0]^^(a+0) *> r).
Local Opaque p4 Lp.
(* The first gap can pay for any input residue. The remaining train
   ends at residue two, where the terminal Dd appends three digits. *)
Lemma plain_train Hd q p I :
 1<=p -> hv Hd=0%Z -> (16*Z.of_nat q+26<=p4 p<=I)%Z ->
 vobj (KE,Hd,q,I) (OA (dtsN p) 0)=Some (KV,Hd,endSize q p,(64*trv p I+80)%Z).
Proof.
 intros P H (D & B).
 assert (A:ordinary KE q I p).
 { left. split;[reflexivity|right;rewrite <-p4_eq;lia]. }
 pose proof (trv_credit p I 2 ltac:(lia) ltac:(lia)) as T.
 cbn [vobj]. rewrite (train_ends _ Hd _ _ _ A ltac:(lia)).
 unfold vend,lval. rewrite H,Z.mul_0_l. destruct p;[lia|]. rewrite bres_trv. cbn [Nat.ltb Nat.even andb].
 match goal with |- context[(?x <=? ?y)%Z] => rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end.
 change (Z.of_N 0) with 0%Z. rewrite Z.sub_0_r. reflexivity.
Qed.
(* In both lengths of the descent the charged prefix has the same
   width formula and leaves the same train. Count the two parts once. *)
Lemma live_train k q I x a p room Hd z J :
 1<=p -> hv Hd=0%Z -> (16*Z.of_nat z+26<=p4 p<=J)%Z ->
 a+fzcl x=8*Lp p+4*x+12 ->
 LandsAll k KE [0] q I room (bare_frozen x a) (fbehind1 p 0) (KE,Hd,z,J) ->
 StepOKC (k,[0],q,I) (bare_frozen x a) (8*Lp p+4*x+19) (KV,Hd,endSize z p,(64*trv p J+80)%Z).
Proof.
 intros P H B A L.
 refine (finish_word _ _ _ (fbehind1 p 0) (olen1 (OA (dtsN p) 0)) (KE,Hd,z,J) _ _ _).
 - set (M:=fzBL x 0 ++ [S1] ++ [S0]^^(a+0)).
   replace (8*Lp p+4*x+19) with (length M).
   2: { unfold M. rewrite !length_app,lin3e107_cons.len_p1,lin3e131_tgw.frozen_cells. cbn [length]. lia. }
   replace (olen1 (OA (dtsN p) 0)) with (length (trainL (map N.to_nat (dtsN p))++Dd)).
   2: { rewrite length_app,trainL_len. reflexivity. }
   refine (land_step _ _ _ _ _ _ _ _ M _ _ _ _ (fun _=>L)).
   + intro r. unfold M. rewrite !Str_app_assoc. exact (fzB_L x 0 _).
   + intro r. unfold fbehind1. rewrite dts_train by lia. rewrite trainR_L,Str_app_assoc. reflexivity.
 - pose proof (lin3f79_base.vobj_ok _ _ _ (plain_train Hd z p J P H B)) as T.
   intros W G R l n r. unfold fbehind1. rewrite dts_train by lia. exact (T W G R l n r).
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

Module lin3e609_death.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e17_any lin3e82_word lin3e88_pure
 lin3e107_cfold lin3e51_wakef lin3e133_frzb lin3e136_fs lin3e136_gap lin3e213_train lin3e216_room lin3e401_first
 lin3e401_scale lin3e402_end lin3f79_base lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 bres.
(* With no blank before the frozen word it just extends X. Every
   suffix of this length leaves enough credit for the final descent. *)
Lemma suffix_credit q p X T :
 far_scale q p -> (4<=Ew X)%Z -> length T=S (S p) ->
 (12*Z.of_nat (S (p+S q))<=Ew (X++T))%Z.
Proof.
 intros (P & Q & _) E L. pose proof (lin3e138_carry.Ew_lb T) as D.
 rewrite Ew_app,L,<-p4_eq. rewrite L,<-p4_eq,fourS in D.
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as A. rewrite <-p4_eq in A.
 pose proof (compare_p4 p (S (S p)) ltac:(lia)).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (S (S p))) ltac:(lia) E). lia.
Qed.
Theorem zero_death q p I W G l n :
 let y:=p+S q in far_scale q p -> enoughV q p I -> bres I=0 -> Rep (KV,[0],q,I) W G ->
 (Z.of_nat (n+cl KV [0%nat] W+N.to_nat G)<=p4 y)%Z ->
 exists X, cfgS (KV,[0],q,I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S1] *> 0inf))
   -[tm]->+ died y l X /\
 (p4 (S (S y))<=Z.of_nat X-2 /\ Z.of_nat X<=128*p4 y)%Z.
Proof.
 intros y Scale (_ & Low & _) M R Cap.
 pose proof (four_pos (S (S p))).
 destruct (landingC KV [0] q I W G R ltac:(unfold lval;change (hv [0]) with 0%Z;lia))
   as (X & NE & L & _ & E & Run).
 destruct (Run l n (fzB p ([S1] *> 0inf))) as (a & Path & Paid).
 set (T:=pC::pA::blk p (Lp p-2)). set (Y:=X++T).
 assert (LT:length T=S (S p)) by (unfold T;cbn [length];rewrite blk_len;reflexivity).
 assert (LY:length Y=S y) by (unfold Y,y;rewrite length_app,L,LT;lia).
 assert (Floor:(12*Z.of_nat (S y)<=Ew Y)%Z).
 { refine (suffix_credit _ _ _ _ Scale _ LT). unfold lval in E. change (hv [0]) with 0%Z in E. lia. }
 assert (RY:Rep (K1,[0],S y,Ew Y) Y 0).
 { split;[intro K;rewrite K in LY;discriminate|]. split;[exact LY|]. split;[reflexivity|].
   unfold Eh. change (hv [0]) with 0%Z. lia. }
 destruct (death_blank _ _ 0 (S y) (Ew Y) ltac:(unfold y;lia) K1 0
    (StepOKL_weak _ _ _ _ (StepOKL_id _)) ltac:(lia) Y 0 RY l a) as (v & Finish & Price).
 exists v. split.
 - eapply evstep_progress_trans;[exact Path|]. rewrite M. replace (S y-1) with y in Finish by lia.
   change (cfgR l a (regV [0] X) (tc (vtail X) *> fzB p ([S1] *> 0inf)) -[tm]->+ died y l v).
   unfold cfgR,CHr. rewrite (frozen_V_g0_ident p [0] X _ ltac:(destruct Scale;lia) NE). exact Finish.
 - cbn [clS tofs] in Price. rewrite cl_P,LY in Price by (try discriminate;reflexivity).
   change (hc [0]) with 3 in Price. change (tlen (kT K1)) with 1 in Price.
   pose proof (cellsW_le Y) as C. pose proof (Ew_ub Y) as U. rewrite LY in C,U.
   rewrite <-p4_eq,!fourS in U. rewrite !fourS in Price |- *.
   pose proof (lin3e38_lvk.p4_lin y ltac:(unfold y;destruct Scale;lia)) as A. rewrite <-p4_eq in A.
   split;lia.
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
   replace (S y-1) with y by lia. reflexivity.
 - fold y in Price. split;[pose proof (four_pos (S (S y)));lia|exact Price].
Qed.
End lin3e620_ceil.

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

Module lin3e621_contact.
Import List lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e51_wakef lin3e82_word lin3e98_frz0 lin3e107_frzv lin3e107_cfold
 lin3e116_abs lin3e131_frzv3 lin3e131_tgw lin3e136_gap lin3e138_life1 lin3e201_absorb lin3e213_train lin3e214_end lin3e216_room lin3e292_space
 lin3e401_first lin3e401_scale lin3e611_train lin3e612_bound lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 Lp.
(* At residue one the first digit belongs to the descent, so the
   surviving train is shorter by one. The two turns give the same
   bounds on the credit J carried into that train. *)
Lemma positive_contact q x p I :
 64<=p -> far_scale q x -> enoughV q x I -> (4*I<=3*p4 (S q)+608)%Z ->
 ((bres I=1 /\ x=S p) \/ (2<=bres I<=3 /\ x=p)) ->
 exists a J, (p4 q<=3*J /\ J+8*p4 p<=2*p4 q)%Z /\
 StepOKC (KV,[0],q,I) (bare_frozen x a) (8*Lp p+4*x+19) (KV,[],endSize q p,(64*trv p J+80)%Z).
Proof.
 intros P (_ & Q & D) (_ & Low & High) Top Case.
 assert (PX:p<=x<=S p) by (destruct Case as [(H & E)|(H & E)];lia).
 pose proof (compare_p4 p x ltac:(lia)).
 pose proof (compare_p4 (6+p) q ltac:(lia)) as Wide.
 rewrite p4plus in Wide. change (p4 6) with 4096%Z in Wide.
 pose proof (mvn_margin q p P ltac:(lia)) as Budget.
 pose proof (p4_Lp p) as LP. rewrite fourS in LP,Top.
 rewrite (fourS (S x)),(fourS x) in Low,High. rewrite (fourS q) in High.
 unfold cost1 in Budget.
 destruct Case as [(B & ->)|(B & ->)].
 - destruct (even_space p ltac:(lia)) as (Y & A & E & F).
   exists (pad p), ((4*p4 q-I+5)/2-Z.of_nat (6*Lp p))%Z. split;[split;lia|].
   eapply live_train with (room:=6*Lp p-3);[lia|reflexivity|lia| |].
   + rewrite fzcl_eq,E. cbn [rl rtl] in F |- *. lia.
   + assert (EZ:forall r, bare_frozen (S p) (pad p) r = fzV Y ([S1] *> [S0]^^(pad p+0) *> r)).
     { intro r. unfold bare_frozen,fzB,fzV. rewrite E. reflexivity. }
     unfold LandsAll,lval. rewrite B. change (hv [0]) with 0%Z. rewrite Z.mul_0_l.
     split;[lia|]. intros X HX LX EX EL. subst q. rewrite (p4_eq (length X)) in *.
     turn_law (frozen_V_law_hdN _ _ _ _ (wake_touch1 p Y ltac:(lia) A _ 0 F) 0).
 - exists (Nfz p), ((4*p4 q-I+4+3*Z.of_nat (bres I))/2-Z.of_nat (6*Lp p))%Z.
   split;[split;lia|]. eapply live_train with (room:=6*Lp p);[lia|reflexivity|lia| |].
   + rewrite fzcl_eq. apply frz_room0.
   + pose proof (mv3_le (2*q) q ltac:(lia)).
     unfold LandsAll,lval. change (hv [0]) with 0%Z. rewrite Z.mul_0_l.
     split;[lia|]. intros X HX LX EX EL. subst q. rewrite (p4_eq (length X)) in *.
     turn_law (objV_g23_hd _ _ _ (fun l gg D L m r => v3_stack1 p _ 0 l gg D L m r ltac:(lia) (frz_room0 p)) (bres I) 0).
Qed.
End lin3e621_contact.

Module lin3e608_fold.
Import lin3e476_step lin3e93_sweep lin3e96_ind lin3e107_cfold.
Local Open Scope nat_scope.
Definition counted m s W G n obj :=
 cfgS s W (Lpin m) n ([S0]^^(N.to_nat G) *> obj 0inf).
Definition mass s W G n len := n+clS s W+N.to_nat G+len.
End lin3e608_fold.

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
 length (vPairL p Y (DV p+g))=8*Lp p+4*p+18+g.
Proof.
 intros P H. unfold vPairL. rewrite !length_app,!len_p1,flat_len.
 pose proof (DV_closed p ltac:(lia)) as E. unfold clV,vT2 in *. rewrite <-H in E.
 unfold tlen in E. cbn [rl rtl] in *. lia.
Qed.
End lin3e624_even.

Module lin3e624_run.
Import Individual62 ES_v3 lin3r_rules lin3k_phi List Arith Lia NArith ZArith Bool lin3e107_cfold lin3e17_val lin3e233_word lin3e233_middle lin3e292_room
 lin3e292_odd lin3e292_even lin3e292_train lin3e136_fs lin3e292_choose lin3e402_finish lin3e126_dv lin3e133_foldv lin3e133_vlife lin3e52_even lin3e624_price
 lin3e624_even lin3e240_wake lin3e107_cfold lin3e133_vcell lin3e116_abs lin3e213_train lin3e93_sweep ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition vSize o p := 8*Lp (widthAt o p)+4*p+18.
(* A short V contact descends to level p-1, which must be positive.
   The separation hypothesis of ice_contact gives p >= 20. *)
Definition vPad (o:bool) p := if o then NV (S p)+0 else DV p+0.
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
   rewrite EZ. cbn [negb]. replace (vSize false p) with (length (vPairL p Y (DV p+0)))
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
Import lin3e105_skel lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e126_foldz lin3e233_pass
 lin3e740_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Definition finishPay P := Z.to_nat (p4 P).
Definition finalTrain P p := lastObj p (finishPay P).
Theorem far_train3 r P hh q p b s :
 (1<=r)%Z -> trainRoom P q p -> margin r (p4 P) KE hh q b s ->
 exists a,vobj s (finalTrain P p)=Some a /\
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
 cbn [finalTrain lastObj vobj]. rewrite T. exact O.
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
 exists d,vobj s (lastTrain P p)=Some d /\ margin r (p4 P) K1 h (q+p+3) (rN (N.of_nat (finishPay P))) d.
Proof.
 intros R L LP Q Y F. destruct (pay_train r P KE h q 4 s (S p) R L ltac:(discriminate) ltac:(lia) Q (N2Z.is_nonneg _) F) as (u & E & Next).
 pose proof (big_price P L) as B. pose proof (small_cost P (q+S p) L ltac:(unfold limit in Y;lia)) as C. assert (G:Z.of_N (N.of_nat (finishPay P))=p4 P) by (unfold finishPay;lia).
 destruct (end_KE r (p4 P) h (q+S p) u (N.of_nat (finishPay P)) R B ltac:(lia) ltac:(lia) Next) as (d & O & Good).
 exists d. split;[cbn [lastTrain vobj];rewrite E;exact O|]. replace (q+p+3) with (q+S p+2) by lia. exact Good.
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
Import lin3r_rules lin3r_round lin3e82_word lin3e107_cfold lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e116_abs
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
 - destruct (freeze_blank _ _ _ (3+y) _ ltac:(lia) KV
     (vendC_ok _ _ _ _ Test) Bound W G R l [] n) as (X & Run & Price).
   eexists. split;[rewrite zinf in Run;exact Run|].
   exists X. split;[reflexivity|]. rewrite Price. cbn [length endc lin3e136_frz.freeze_count isV].
   change (length lin3e50_btrain.Db) with 14. unfold lin3e292_train.tag,exitValue. lia.
 - destruct (death_blank _ _ _ (2+y) _ ltac:(lia) K1 0
     (vendC_ok _ _ _ _ Test) ltac:(cbn [extent] in Bound;lia) W G R l n) as (X & Run & Price).
     cbn [lin3e136_gap.tofs] in Price.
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
Definition sEA (m : nat) : sst :=
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let V := VO m0 l in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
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
 rrOf ka nn t G R = trailR (lead ka nn t G) (den R 0inf).
Proof.
 intros K E. unfold rrOf,lead. rewrite trailR_app,map_map. cbn [trailR].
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
 exists a,BRead s P g a /\ margin r' (p4 (Pnx P)) K1 (1-h) (w+2) (residueB P g) a.
Proof.
 intros w H1 R R' Word W Q1 Band HA H Up. destruct (upper_cost _ _ W) as ([_ U] & _). destruct W as (M & Q & D). fold (limit (2*P+1)) in D.
 unfold priceB in Band.
 assert (Check:bchkV (2*P+3) g=true) by (apply size_check;[exact Word|unfold frozenCost in Band;lia]).
 pose proof (room_frozen P A M HA) as Rm. pose proof (small_cost (2*P+1) q ltac:(lia) ltac:(unfold limit in D;lia)) as B0.
 assert (Dw:w<=limit (2*P+1)) by (unfold w;lia).
 pose proof (small_cost (2*P+1) (q+h-1) ltac:(lia) ltac:(unfold w,limit in *;lia)) as B1. pose proof (small_cost (2*P+1) w ltac:(lia) Dw) as B2.
 change (p4 (2*P+1)<=Z.of_N (6*lin3b1_jump.LpN (2*P+3-1))<=64*p4 A)%Z in Rm.
 destruct (frozen_any r (p4 A) lin3e131_frzt1.FromV1 h q 1 (2*P+3) s g (frozenCost P) R (big_price A ltac:(lia)) Q H
    ltac:(cbn [lin3e131_frzt1.train_size];lia) ltac:(cbn [lin3e131_frzt1.train_size lin3e131_frzt1.sourceK isV];lia)
    (lin3e131_tgw.charge_short _ _ Check) ltac:(unfold bokP;cbn [lin3e131_frzt1.accepts];lia)) as (v & E & J1).
 destruct (pay_train r A KE (1-h) (q+h-1) 5 v (2*P+2) R ltac:(lia) ltac:(discriminate) ltac:(lia) ltac:(lia)) as (u & V & G);[|exact J1|].
 { cbn [mkGc]. replace (2*P+2-1) with (2*P+1) by lia. rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L (2*P+1)) as E4. rewrite <-p4_eq,p4S' in E4. pose proof (big_price (2*P+1) ltac:(lia)). lia. }
 destruct (end_KE r' _ (1-h) w u (g-frozenCost P)%N R' (big_price (Pnx P) ltac:(unfold Pnx;lia)) ltac:(unfold w;lia) ltac:(lia) (Up u G)) as (a & Z0 & K).
 exists a. split;[|exact K]. refine (finish_contact _ _ _ _ _ _ _ _ E _ Z0).
 cbn [lin3e131_frzt1.train_size]. replace (2*P+3-1) with (2*P+2) by lia. exact V.
Qed.
End lin3e734_frozen.
