(* 51 former files, each a module of its old name. *)
From L3 Require lin3e224_bounds.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late e0_to_e0_fastphi e101_to_e106_link
 e101_to_i18_meter e108_to_xv8_fall e112_to_e216_room e115_to_e211_gate e121_to_e202_path e126_to_e402_gate e12_to_e12_place e131_to_f79_base
 e133_to_e240_wake e134_to_i06_rear e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e201_to_e203_parent
 e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e22_to_e57_ev e25_to_e67_next e28_to_e28_merge e33_to_e509_amount
 e35_to_e702_origin e360_to_e496_extra e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e494_to_h10_route e50_to_e87_run e51_to_e107_sweep e54_to_e90_res
 e56_to_e84_odd e63_to_e72_lev e72_to_e76_num e74_to_e96_ind e78_to_e89_e83 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary
 e98_to_e106_ev e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e123_chk lin3e233_train.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e292_train.
Import lin3e17_val lin3e213_train lin3e240_guard lin3e116_abs lin3e240_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition tag (o:bool) := if o then K1 else KE.
Definition headAt (o:bool) := if o then [] else [0%nat].
Definition lane o q I : sst := (tag o,headAt o,q,I).
Theorem train_after o q p I :
 scales4 q p -> p4 q<=3*I -> (o=true -> Nat.even (bres I)=true) ->
 vtrain (lane o q I) (dtsN p)=Some (lane o (p+q) (trv p I)).
Proof.
 intros H D C.
 destruct (train_limits _ _ I H) as (A & _ & T).
 apply train_ends.
 - destruct o;[right;exact (conj eq_refl (C eq_refl))|exact A].
 - destruct (wake_space _ _ H) as (_ & B & _). pose proof (four_pos p). nia.
Qed.
End lin3e292_train.

Module lin3e292_end.
Import lin3e93_frz lin3e107_cfold lin3e213_train lin3e214_end lin3e240_guard lin3e116_abs lin3e38_lvk lin3e240_train lin3e292_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition waitDb z := (32*z+72)%nat.
Definition extent (o:bool) z := if o then (3+z)%nat else (2+z)%nat.
Definition exitValue (o:bool) z J :=
 (if o then 64*J+152 else 16*J+16)-Z.of_nat (waitDb z).
Definition exitDb (o:bool) z J : sst :=
 (if o then KV else K1, headAt o,extent o z,exitValue o z J).
Lemma train_lower q p I :
 scales4 q p -> p4 q<=3*I ->
 bres (trv p I)=2%nat /\ p4 (p+q)<=4*trv p I.
Proof.
 intros H L. destruct (wake_space _ _ H) as (_ & D & _).
 destruct (train_limits _ _ I H) as (_ & R & T).
 split;[exact R|]. rewrite p4plus. pose proof (four_pos p). nia.
Qed.
(* All the Db returns use the same amount of blank tape. A linear
   amount of credit is enough, irrespective of the head position. *)
Lemma finish_guard o Hd z J :
 bres J=2%nat -> 4*Z.of_nat z+8<=J ->
 vend (tag o,Hd,z,J) false (N.of_nat (waitDb z))=
   Some (if o then KV else K1,Hd,extent o z,exitValue o z J) /\
 12*Z.of_nat (extent o z)<=exitValue o z J.
Proof.
 intros M A.
 assert (L:J<=lval Hd z J).
 { unfold lval,lin3e82_word.hv. pose proof (four_pos (S z)).
   destruct Hd as [|h [|x t]];nia. }
 split.
 - unfold vend. cbv zeta. rewrite M.
   replace (Z.of_N (N.of_nat (waitDb z))) with (Z.of_nat (waitDb z)) by lia.
   destruct o;cbn [tag Nat.even Nat.odd];unfold waitDb.
   all: repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
     rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end;reflexivity.
 - unfold extent,exitValue,waitDb;destruct o;lia.
Qed.
Theorem train_exit o q p I :
 let z:=(p+q)%nat in
 scales4 q p -> p4 q<=3*I -> (o=true -> Nat.even (bres I)=true) ->
 StepOKC (lane o q I) (fbehind p (waitDb z)) (length (fbL p (waitDb z)))
     (exitDb o z (trv p I)) /\
 12*Z.of_nat (extent o z)<=exitValue o z (trv p I).
Proof.
 intros z H L C.
 pose proof (vtrainC_ok _ _ _ (train_after o q p I H L C)) as R. rewrite dts_dtsN in R.
 destruct (train_lower _ _ _ H L) as (B & A).
 pose proof (p4_lin (p+q) ltac:(destruct H;lia)) as Lin. rewrite <-p4_eq in Lin.
 destruct (finish_guard o (headAt o) z _ B ltac:(unfold z;destruct H;lia)) as (V & T).
 split;[|exact T]. pose proof (vendC_ok _ _ _ _ V) as D. rewrite Nat2N.id in D.
 rewrite fbL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
End lin3e292_end.

Module lin3e292_room.
Import lin3k_phi lin3e240_wake lin3e136_gap lin3e213_train lin3e214_end lin3e216_room lin3e240_guard lin3e201_budget lin3e126_frz2 lin3e233_middle
 lin3e93_sweep.
Local Open Scope Z_scope.
Definition separation (q p:nat) := (20<=p /\ p+6<=q /\ q+4<=3*p)%nat.
Lemma both_scales q p : separation q p ->
 scales4 q (S p) /\ scales4 (S q) p /\ scales4 (S q) (S p).
Proof. unfold separation,scales4;lia. Qed.
Lemma debit_bound q p : separation q p ->
 Z.of_nat (debit q)<=p4 p.
Proof.
 intros (P & Q). pose proof (cost_upper p P) as B. rewrite <-p4_eq in B.
 eapply Z.le_trans;[|exact B]. apply Nat2Z.inj_le. unfold debit.
 assert (H:(q<=4*p+7)%nat) by lia.
 assert (M:forall x y, (x<=y -> mk2 (2*x+1) x<=mk2 (2*y+1) y)%nat).
 { intros x y U. unfold mk2. repeat first [apply Nat.mul_le_mono |apply Nat.add_le_mono |lia]. }
 specialize (M _ _ H). lia.
Qed.
Lemma ranges q p I : separation q p -> lin3e233_middle.middle q I ->
 Z.of_nat (debit q)<=p4 p /\
 4096*p4 p<=p4 q /\ 100<=p4 p /\
 Z.of_nat (6*Lp p)=8*p4 p-2 /\ Z.of_nat (6*Lp (S p))=32*p4 p-2 /\
 Z.of_nat (wakeCost q)+100<=4*p4 p /\ p4 q<=2*I /\ I<=2*p4 q.
Proof.
 intros A H. destruct (wake_space _ _ (proj1 (both_scales q p A))) as (B & _ & D).
 rewrite fourS in B,D. pose proof (p4_Lp p) as E. rewrite fourS in E.
 pose proof (compare_p4 (S (S (S (S (S (S p)))))) q ltac:(destruct A;lia)) as G.
 rewrite !fourS in G.
 split;[exact (debit_bound _ _ A)|]. unfold lin3e233_middle.middle in H.
 pose proof (scale_square p ltac:(destruct A;lia)). repeat split;try lia;nia.
Qed.
End lin3e292_room.

Module lin3e292_choose.
Import lin3k_phi lin3e93_frz lin3e107_cfold lin3e213_train lin3e240_guard lin3e116_abs lin3e233_middle lin3e292_room lin3e292_train lin3e292_end
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition parity I := negb (Nat.even (bres I)).
Definition widthAt (o:bool) p := if o then S p else p.
Definition creditAt (o:bool) q p I :=
 if o then -2*I-34+8*p4 q-Z.of_nat (6*Lp (S p)-6)
 else 4*I+2-Z.of_nat (6*Lp p-3).
Definition heightAt o q p := (widthAt o p+S q)%nat.
Definition sizeAt o q p := extent o (heightAt o q p).
Definition score o q p I := exitValue o (heightAt o q p) (trv (widthAt o p) (creditAt o q p I)).
Definition resultDb o q p I := exitDb o (heightAt o q p) (trv (widthAt o p) (creditAt o q p I)).
Lemma train_ready o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 scales4 (S q) (widthAt o p) /\
 p4 (S q)<=3*creditAt o q p I /\
 (o=true -> Nat.even (bres (creditAt o q p I))=true).
Proof.
 intros S0a M.
 destruct (ranges _ _ _ S0a M) as (A & B & C & D & E & F & H).
 split;[destruct o;destruct (both_scales _ _ S0a) as (_ & J & K);assumption|].
 split;[unfold creditAt;rewrite fourS;destruct o;lia|].
 intros ->. destruct (bres_spec (creditAt true q p I)) as (d & T & L).
 unfold creditAt at 1 in T. cbv beta iota in T.
 destruct (bres (creditAt true q p I)) as [|[|[|[|b]]]];try reflexivity;lia.
Qed.
Theorem after_contact o q p I :
 separation q p -> lin3e233_middle.middle q I ->
 let t:=widthAt o p in let g:=waitDb (heightAt o q p) in
 StepOKC (lane o (S q) (creditAt o q p I)) (fbehind t g) (length (fbL t g)) (resultDb o q p I) /\
 12*Z.of_nat (sizeAt o q p)<=score o q p I.
Proof.
 intros A M. destruct (train_ready o _ _ _ A M) as (H & L & R).
 exact (train_exit o _ _ _ H L R).
Qed.
End lin3e292_choose.

Module lin3e292_space.
Import lin3r_round lin3k_phi lin3b1_jump lin3e51_wakef lin3e93_frz lin3e240_wake lin3e201_budget lin3e126_frz2 lin3e51_vbf lin3e233_middle
 lin3e292_room lin3e51_blife lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition pad p := 8*Lp p+4*p+16-rl (Tp::T1::fzr (S p)).
Lemma even_space p : 20<=p ->
 exists Y, Tp::T1::Y=enc (phiO p (2*Lp p-2)) /\
 fzr (S p)=T0::T1::Y /\
 pad p+rl (Tp::T1::Y)=8*Lp p+4*p+9.
Proof.
 intro P. destruct (fzr_split (S p) ltac:(lia)) as (Y & E & F).
 replace (S p-1) with p in E by lia.
 exists Y. split;[exact E|]. split;[exact F|].
 pose proof (clO_le p (2*Lp p-2)) as H. unfold clO in H. rewrite <-E in H.
 pose proof (lin3e51_blife.Lp_ge p). unfold pad. rewrite F. cbn [rl rtl] in *. lia.
Qed.
Definition fuel q := 4*(mk2 (2*q+1) q+1)+32*q+40.
Definition light q := 4*(mf q+1)+12*q+12.
Lemma fuel_bounds q p I : separation q p -> lin3e233_middle.middle q I ->
 fuel q+3<=6*Lp p /\ light q+6<=6*Lp (S p) /\
 (Z.of_nat (fuel q)+6<=4*I+2 /\
 2*I+Z.of_nat (light q)+50<=8*p4 q /\ 8<=I)%Z.
Proof.
 intros S0 M. destruct (ranges _ _ _ S0 M) as (A & B & C & D & E & F & H).
 unfold debit in A. unfold wakeCost in F. unfold fuel,light. lia.
Qed.
End lin3e292_space.

Module lin3e292_even.
(* At an even residue K1 uses one fewer pair of the frozen word. *)
Import lin3r_rules lin3k_phi lin3e82_word lin3e107_frzv lin3e233_word lin3e233_middle lin3e292_room lin3e292_space lin3e292_choose lin3e292_train
 lin3e240_wake lin3e107_cfold lin3e93_sweep lin3r_round lin3t_round lin3e90_dig lin3e126_foldz lin3e213_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem wakes_even q p I Y far beh Mo Mb :
 (forall D K3 l n r, sweepE [3] (enc D)=End (stkL (0::K3)) ->
  cfgR l n (enc (2::D)) (tc t1 *> rs (T1::Y) (far r)) -[tm]->+ cfgR l (3+n) (enc (2::rev K3)) ([S0]^^(6*Lp p-3) *> beh r)) ->
 (forall r,lin3e107_frzv.fzV Y (far r)=Mo *> r) -> (forall r,beh r=Mb *> r) ->
 separation q p -> lin3e233_middle.middle q I -> Nat.even (bres I)=true ->
 before_word (firstOdd q I) (fun r=>lin3e107_frzv.fzV Y (far r)) (length Mo)
             beh (length Mb) (lane false (S q) (creditAt false q p I)).
Proof.
 intros WK EO EB A M C.
 refine (land_step K1 [0] q I KE (6*Lp p-3) _ _ _ _ _ EO EB _).
 intros _. destruct (fuel_bounds _ _ _ A M) as (U & _ & D & _ & L).
 apply Nat.even_spec in C. destruct C as (e & E).
 assert (He:e<=1) by (destruct (bres_spec I);lia).
 unfold fuel,LandsAll,lval,lane,creditAt in *. cbn [tag headAt hv]. rewrite E,p4_eq.
 split;[lia|]. intros X HX LX EX EL. subst q.
 lin3e131_tgw.turn_law (lin3e126_frz2.frozen_t1_law_hdN e He _ _ _ _ WK 0).
Qed.
End lin3e292_even.

Module lin3e498_band.
Import Individual62 ES_v3 List Arith Lia NArith ZArith Bool lin3e35_kap lin3e20_zone lin3e89_tokj lin3e83_law lin3e94_reg lin3e92_inv lin3e38_l1c lin3e35_hcr
 lin3e38_sz lin3e223_place lin3e38_k2 lin3e224_balance Znumtheory Zpow_facts lin3e18_geo lin3e27_geo lin3e38_fin lin3e224_class lin3e224_bounds
 lin3e224_margin lin3e224_guard lin3e480_prices lin3e134_tok ListNotations.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque Z.of_nat N.of_nat lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e223_place.upperP.
Theorem early_tiny ka i t :
 (4<=ka)%nat -> expOK i (2+t) -> (i+20<=12*ka)%nat ->
 let v:=vv (crK ka) (remT ka i (2+t)) in
 1<=v /\ 100000000000000000000*v<=4^Z.of_nat (PK ka).
Proof.
 intros H E M v. assert (K:(3<=ka)%nat) by lia.
 pose proof (Yq_pos ka K i (2+t) ltac:(lia) E) as Z0.
 pose proof (Bq_pos ka) as B.
 split.
 - unfold v. rewrite (vv_tok ka K i (2+t) ltac:(lia) E).
   pose proof (Z.mul_pos_pos (17*Yq ka i (2+t)) (5*Bq ka-1) ltac:(lia) ltac:(lia)). lia.
 - assert (F:expOK (i+20) (2+t)) by (unfold expOK in *;lia).
   pose proof (proj1 (linear_price ka (i+20) (2+t) H ltac:(lia) M F)) as C.
   destruct (remT_range ka K (i+20) (2+t) ltac:(lia) F C) as (_ & T & _).
   pose proof (regP ka K) as R. rewrite (AP_R _ R) in T.
   pose proof (L_A _ R) as L.
   pose proof (far_index ka i (2+t) 10 K ltac:(lia) E) as D.
   change (256^Z.of_nat 10) with 1208925819614629174706176 in D.
   change (2*10)%nat with 20%nat in D. fold v in D.
   pose proof (far_index ka i (2+t) 9 K ltac:(lia) E) as D9.
   change (2*9)%nat with 18%nat in D9. fold v in D9.
   pose proof (remT_f ka K (i+18) (2+t) ltac:(lia) ltac:(unfold expOK in *;lia)) as G.
   replace (i+18+2)%nat with (i+20)%nat in G by lia.
   pose proof (proj1 (linear_price ka i (2+t) H ltac:(lia) ltac:(lia) E)) as A. destruct (remT_range ka K i (2+t) ltac:(lia) E A) as (J & _).
   pose proof (hcr0_K ka K) as C0.
   assert (J9:0<=remT ka (i+18) (2+t)).
   { change (256^Z.of_nat 9) with 4722366482869645213696 in D9.
     unfold v,vv in D9. clear - D9 J C0. lia. }
   unfold vv in D. clear - G J9 T L D. lia.
Qed.
Local Transparent Z.of_nat N.of_nat lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e223_place.upperP.
Definition highBand ka r :=
 lo2K ka<=r /\ 0<=D02K ka+4*r<=4^Z.of_nat (upperP ka) /\ 0<=vL lam2 (kap2K ka) r.
Theorem early_band ka i t :
 (4<=ka)%nat -> expOK i (2+t) -> (i+20<=12*ka)%nat ->
 highBand ka (balanced ka (remT ka i (2+t))).
Proof.
 intros H E M. assert (K:(3<=ka)%nat) by lia.
 destruct (early_tiny ka i t H E M) as (V & Y).
 pose proof (proj1 (linear_price ka i (2+t) H ltac:(lia) ltac:(lia) E)) as A.
 destruct (remT_range ka K i (2+t) ltac:(lia) ltac:(unfold valOKh,expOK in *;lia) A) as (X & _).
 pose proof (hcr0_K ka K) as C.
 pose proof (regP ka K) as R. pose proof (lin3e38_sz.A_big _ R) as L.
 pose proof (n_A _ R) as D.
 pose proof (slope_bound _ L) as S0'. rewrite <- (FF_A ka K) in S0'.
 fold (upperSlope ka) in S0'.
 pose proof (balance_bound _ (Z.of_nat (PK ka)) (remT ka i (2+t)) (crK ka) (upperSlope ka) L ltac:(lia) ltac:(lia)
    ltac:(lia) C V Y S0') as B.
 assert (P:0<=vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t)))).
 { rewrite factor_balance. apply Z.mul_nonneg_nonneg;[|lia].
   unfold magnify. assert (0<=upperSlope ka) by (clear - L S0';nia). lia. }
 split;[|split;[|exact P]];clear P;
 unfold balanced,upperBalance,upperBase;rewrite step_delta,(compact_con ka K);
 unfold lo2K,D02K,lin3e15_ucls.RloG;change (lin3e15_ucls.ub lin3e15_inst.ucfz) with 3%N;try rewrite raised_power;unfold Pnx;clear - B;lia.
Qed.
End lin3e498_band.

Module lin3e498_cross.
Import lin3e17_val lin3t_round lin3b1_jump lin3e212_merge lin3e20_asc lin3e9_unit lin3e9_inv lin3e223_place Znumtheory Zpow_facts lin3e38_fin lin3e15_cross lin3e15_inst
 lin3e17_valb lin3e224_cross lin3e498_band lin3e28_merge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition highWindow ka h k c :=
 WokG (AP (upperP ka)) ucfz (upperP ka) h c=true /\
 mwin false (upperP ka) k h
 (Z.to_N ((D02K ka+4*c) mod 4^Z.of_nat (S (S h))))=true.
Theorem window_cross ka s n G h k c :
 (3<=ka)%nat -> (s<=2*LpN (S (upperP ka)))%N ->
 let d:=Z.of_N G-Z.of_N (bOf (S (upperP ka)) s) in
 highBand ka d -> d mod mZ h=c -> highWindow ka h k c ->
 let P:=upperP ka in let L:=bigSix ka in
 exists s1 n1 rho m,
 Crosses P s n G [L] [bigToken s n] s1 n1 (L-100) /\
 mergeB (S P) s1 n1 (L-100) (dtsN P)=Some (qHigh ka,rho,m) /\
 highPaid ka d rho m.
Proof.
 intros K T d (B & Band & _) C (Wo & Win). exact (high_cross ka h k c s n G K T B Band C Wo Win).
Qed.
End lin3e498_cross.

Module lin3e366_train.
Import Individual62 lin3e17_val lin3e38_lvk lin3e51_sweepv lin3e203_ret lin3e216_room lin3e213_train lin3e107_sweep lin3e233_mark lin3e233_train
 lin3e213_contact lin3r_rules lin3d25_train lin3e51_wake lin3e50_btrain lin3e107_cfold
 lin3e233_middle lin3e233_word lin3e292_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition sizeD q p := 3+z3 q p.
Definition chargeD q p := 32*z3 q p+72.
Definition valueD p I := (64*train3 p I+152)%Z.
Definition before_drop q p I j l h r :=
 holding (KV,[0],sizeD q p,(valueD p I-Z.of_nat h)%Z)
   (j+trainMass (S (S p))+14+h) l r.
Lemma crossed_residue p I b :
 bres (valueD p I-Z.of_nat b)=b mod 4.
Proof.
 unfold bres,valueD. pose proof (Nat.div_mod b 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound b 4 ltac:(lia)). lia.
Qed.
Theorem crossD q p I : scales3 q p -> lin3e233_middle.middle q I ->
 let z:=sizeD q p in let b:=chargeD q p in
 (Z.of_nat b+12*Z.of_nat z<=valueD p I<=p4 (S z))%Z /\
 StepOKC (firstOdd q I) (fun r=>trainR (dts (S (S p))) (Db *> [S0]^^b *> r))
   (trainMass (S (S p))+14+b) (KV,[0],z,(valueD p I-Z.of_nat b)%Z).
Proof.
 intros S1 M z b.
 destruct (train3_range _ _ _ S1 M) as (R & L & U).
 assert (J:5<=z3 q p) by (unfold z3;destruct S1;lia).
 pose proof (lin3e38_lvk.p4_lin (z3 q p) J) as T.
 rewrite <-p4_eq in T.
 assert (Y:p4 (S z)=(256*p4 (z3 q p))%Z).
 { unfold z,sizeD. change (p4 (S (S (S (S (z3 q p)))))=(256*p4 (z3 q p))%Z).
   rewrite !fourS. ring. }
 split;[unfold valueD,b,chargeD,z,sizeD in *;lia|].
 assert (C:vobj (firstOdd q I) (OT (dtsN (S (S p))) (N.of_nat b)) =
   Some (KV,[0],z,(valueD p I-Z.of_nat b)%Z)).
 { cbn [vobj]. rewrite (sweep3 _ _ _ S1 M).
   exact (proj1 (finish_guard true [0] (z3 q p) _ R ltac:(lia))). }
 pose proof (lin3f79_base.vobj_ok _ _ _ C) as Step. cbn [objsV olen1] in Step.
 rewrite Nat2N.id,Nat.add_assoc,dts_dtsN in Step. exact Step.
Qed.
End lin3e366_train.

Module lin3e361_rear.
Import Individual62 lin3e35_kap lin3e36_res lin3e136_gap lin3e196_born lin3e36_resK lin3e197_turn lin3e209_supply lin3e216_room lin3e213_train
 lin3e213_pair lin3e20_zone lin3e360_gap lin3e360_pair lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma long_rear ka v b :
 3<=ka ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 (Z.of_nat v<=Z.of_nat b+16*p4 (baseE ka))%Z ->
 (2*p4 (S (S (sizeM ka)))<=Z.of_nat b)%Z.
Proof.
 intros H V B.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (compare_p4 (S (S (S (sizeM ka)))) (S (next_size (P0K ka)))
   ltac:(unfold sizeM,PEof,PK,next_size,end_size,tsize;lia)) as M.
 pose proof (compare_p4 (baseE ka) (sizeM ka) ltac:(unfold baseE,sizeM,PEof,PK;lia)).
 rewrite !fourS in M. rewrite fourS in V. rewrite !fourS. lia.
Qed.
End lin3e361_rear.

Module lin3e225_return.
Import lin3t_round lin3b1_jump lin3r20_round lin3e190_merge lin3e38_lvk lin3e213_train lin3e218_limit lin3e216_room lin3e218_zero lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma train_limit t z : (t<=z)%nat -> (5<=z)%nat ->
 Z.of_nat (trainMass t)<=4*p4 z.
Proof.
 intros T Z0. pose proof (mass_formula t) as M.
 pose proof (lin3e38_lvk.p4_lin _ Z0) as A. rewrite <-p4_eq in A.
 pose proof (compare_p4 _ _ T). lia.
Qed.
Lemma return_limit z b p q g V : (5<=z)%nat -> (p<=z)%nat -> (q<=z)%nat ->
 Z.of_nat b<=64*p4 z -> Z.of_nat g<=p4 z -> 0<=V ->
 Z.of_nat (count0 z V (massO p b g+trainMass q))<=110*p4 z.
Proof.
 intros T P Q B G U.
 pose proof (train_limit _ _ P T). pose proof (train_limit _ _ Q T).
 pose proof (lin3e38_lvk.p4_lin _ T) as A. rewrite <-p4_eq in A.
 unfold count0,credit,massO,bias,width0. lia.
Qed.
End lin3e225_return.

Module lin3e365_budget.
Import List Arith NArith ZArith Lia Individual62 ES_v3 lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e82_word lin3e136_gap lin3e38_lvk
 lin3e208_gaps lin3e197_turn lin3e197_dash lin3e209_supply lin3e216_room lin3e213_train lin3e356_width lin3e214_end lin3e359_end
 lin3e360_gap lin3e35_cst lin3e359_train lin3e359_cross lin3e359_turn lin3e359_walk lin3e225_return lin3e93_sweep ListNotations.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma returned_bound p J : (10<=p)%nat -> windowV p J -> returnV p J<=p4 (S (next_size p)).
Proof.
 intros H A. destruct (regular_train p J H A) as (_ & B & F).
 exact (proj2 (proj2 (regular_end _ _ H B F))).
Qed.
Lemma initial_budget p u w z :
 (10<=p)%nat -> Z.of_nat u<=60*p4 (S p) ->
 Z.of_nat w<=p4 (S p) -> Z.of_nat z<=3*p4 (S (wide p)) ->
 Z.of_nat (u+w+first_cost p z+fee p)<=p4 (S (next_size p)).
Proof.
 intros H U W Z.
 pose proof (train_limit (S (S p)) (wide p) ltac:(unfold wide;lia) ltac:(unfold wide;lia)) as F.
 pose proof (train_limit (2*p) (wide p) ltac:(unfold wide;lia) ltac:(unfold wide;lia)) as T.
 pose proof (p4_Lp (wide p-1)) as L.
 replace (S (wide p-1)) with (wide p) in L by (unfold wide;lia).
 pose proof (compare_p4 (S p) (wide p) ltac:(unfold wide;lia)).
 pose proof (compare_p4 (7+wide p) (S (next_size p)) ltac:(unfold next_size,end_size,tsize,wide;lia)) as A.
 rewrite p4plus in A. change (p4 7) with 16384 in A. rewrite fourS in Z.
 unfold trainMass in *. unfold first_cost,fee. pose proof (four_pos (wide p)). lia.
Qed.
End lin3e365_budget.

Module lin3e365_start.
Import Individual62 lin3r_rules lin3r_round lin3w_wipe lin3e35_kap lin3e360_open lin3e359_return lin3e359_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition start4_at m R v h :=
 let p:=P0K (S m+2) in
 lin3w_wipe.CHr (from_index m 4) [2;v] [Tp] (trainE (next_size p) h R).
End lin3e365_start.

Module lin3e365_merge.
Import Individual62 lin3r_rules lin3e35_kap lin3c3_marker lin3e359_return lin3e359_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition suffix12 m R h := mk6 *> trainE (next_size (P0K (S m+2))) h R.
End lin3e365_merge.

Module lin3e366_join.
Import Individual62 lin3d25_train lin3e35_kap lin3e51_wake lin3e50_btrain lin3e209_supply lin3e359_return lin3e359_end lin3e233_mark lin3e233_train
 lin3e222_child lin3e222_guard lin3e366_train lin3e365_merge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition spanD ka:= next_size (P0K ka)-2.
Definition depthD ka:=sizeD (above ka) (spanD ka).
Lemma scalesD ka : scales3 (above ka) (spanD ka).
Proof. unfold scales3,above,childWidth,PK,spanD,next_size,end_size,tsize,P0K. lia. Qed.
Lemma shapeD m R h : suffix12 m R h =
 trainR (dts (S (S (spanD (S m+2))))) (Db *> [S0]^^h *> R).
Proof.
 unfold suffix12,trainE. replace (next_size (P0K (S m+2))-1) with
 (S (spanD (S m+2))) by (unfold spanD,next_size;lia). reflexivity.
Qed.
Lemma depth_formula ka : 5*depthD ka=13*next_size (P0K ka)+20.
Proof. unfold depthD,sizeD,z3,above,childWidth,spanD,next_size,end_size,tsize,PK. lia. Qed.
End lin3e366_join.

Module lin3e371_drain.
Import lin3r_rules lin3e224_cross lin3e203_ret lin3e371_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition throughD ka z := endHeight (qHigh ka) z.
Definition smallTrain ka z y f :=
 10<=z /\ z+5<=qHigh ka<=2*z /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 z /\ power (throughD ka z)<=Z.of_nat f)%Z.
End lin3e371_drain.

Module lin3e373_return.
Import lin3e230_fire lin3e366_train.
Local Open Scope nat_scope.
Definition jumpSize ka e:=sizeD (third ka) (e-2).
End lin3e373_return.

Module lin3e225_start.
Import lin3e35_kap lin3e20_zone lin3e212_merge lin3e212_short lin3e213_pair lin3e212_edge lin3e115_entry lin3e203_parent lin3e201_apply lin3e216_five
 lin3e216_room lin3e218_return lin3e92_crossz lin3e83_law lin3e37_lean lin3e92_inv lin3e220_merge lin3e38_l1c lin3e221_loop
 lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma small_rem ka i :
 (3<=ka)%nat -> expOK i 2 -> capK ka<=tokJ ka i 2 ->
 remT ka i 2<=8*p4 (PK ka).
Proof.
 intros K V C. destruct (remT_range ka K i 2 ltac:(lia) V C) as (_ & L & _).
 pose proof (regP ka K) as R. rewrite (AP_R _ R) in L.
 pose proof (L_A _ R). rewrite p4_eq. lia.
Qed.
End lin3e225_start.

Module lin3e225_gap.
Import lin3e35_cst lin3b1_jump lin3e35_kap lin3e20_zone lin3e213_pair lin3e203_parent lin3e201_apply lin3e216_room lin3e218_return lin3e104_cst
 lin3e92_inv lin3e212_cost lin3e220_merge lin3e220_branches lin3e220_choice lin3e38_l1c lin3e222_child lin3e219_cost lin3e221_loop lin3e38_sz
 lin3e223_place lin3e223_return lin3e225_start lin3e225_return lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma shrink_merge ka i j w :
 (3<=ka)%nat -> 0<=remT ka i j ->
 (residueM ka i j w<=w)%nat.
Proof.
 intros K V. pose proof (merge_floor _ (szPL ka 0 K) _ V) as B.
 change (4^Z.of_nat (PEof (PK ka))<billM ka i j) in B.
 pose proof (Z.pow_nonneg 4 (Z.of_nat (PEof (PK ka))) ltac:(lia)).
 unfold residueM,remain,signedM. lia.
Qed.
Lemma shrink_upper ka s g :
 (3<=ka)%nat -> (s<=2*LpN (above ka))%N ->
 (upperRemainder ka s g<=g)%nat.
Proof.
 intros K V. rewrite upperSize in V.
 destruct (expense_limit _ _ (regP2 ka K) V) as (U & _).
 pose proof (ccU_K ka K) as C. pose proof (LpN_lin (2*PK ka+3)).
 unfold upperRemainder,gapUpper,upperCost,afterChild,upperP in *. lia.
Qed.
End lin3e225_gap.

Module lin3e206_toll.
Import lin3e203_ret Individual62 lin3e35_kap lin3e17_any lin3e93_sweep lin3e197_turn lin3e197_bounds lin3e197_dash lin3e197_span lin3e91_chain.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition credit m :=
 let p := P0K (S (S m)+2) in
 thrD m + 3*p4 (S (wide p)).
Lemma toll_ceiling p G : permit p G -> toll p G <= 3*p4 (S (wide p)).
Proof.
 intro T. destruct (child_path p G T) as (X & n & (L & E & _) & _).
 pose proof (Ew_ub X) as A. rewrite E,L,<-p4_eq in A.
 pose proof (first_scale (wide p) ltac:(unfold wide;lia)) as B.
 unfold gap1 in B. unfold toll,exitCost. lia.
Qed.
End lin3e206_toll.

Module lin3e358_entry.
Import Individual62 lin3r_rules lin3e35_kap lin3e96_ind lin3e197_bounds lin3e197_span lin3e91_chain lin3e197_guard lin3e91_sweep lin3e206_toll
 lin3c3_marker lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition room_after m gd d :=
 let ka:=(S (S m)+2)%nat in let p:=P0K ka in
 forall k, (k<=4)%nat -> toll p (left_gap ka 0 k)+d<=Z.of_nat gd.
(* Every returning suffix begins with the same six-cell marker.
   The extra credit is unchanged by the common stop. *)
Theorem paid_death m a tail d :
 (exists X,lin3e25_body.Fin X /\ tail=mk6 *> X) ->
 0<=d -> credit m+d<=Z.of_N a ->
 exists gd,lin3d38_level0.Barr0
   (lin3e23_body.retS (List.map N.to_nat (lin3e84_seq.pinchK m)) ([S0]^^(N.to_nat a) *> tail)) -[tm]->+
   DthAt (S m) false gd tail /\
   Z.of_nat gd=minGap m+(Z.of_N a-thrD m) /\ room_after m gd d.
Proof.
 intros (X & F & ->) D A.
 assert (J:thrD m<=Z.of_N a).
 { unfold credit in A. pose proof (four_pos (S (lin3e197_dash.wide (P0K (S (S m)+2))))). lia. }
 assert (Room:forall gd,Z.of_nat gd=minGap m+(Z.of_N a-thrD m) -> room_after m gd d).
 { intros gd G k K. set (ka:=(S (S m)+2)%nat) in *. set (p:=P0K ka) in *.
   pose proof (toll_ceiling _ _ (enabled ka 0 k ltac:(unfold ka;lia) ltac:(lia) K)) as T.
   pose proof (proj1 (range0 m)) as E. unfold credit in A. fold ka p in A. fold p in T.
   change (0<=minGap m) in E. lia. }
 destruct (pinch_death m a 0 X J F) as (gd & E & R).
 pose proof (eq_trans E (regular_gap m _ J)) as G.
 exists gd. exact (conj R (conj G (Room gd G))).
Qed.

Theorem enter_regular m P s c d :
 0<=d -> swForm (SwO P s c) -> credit m+d<=Z.of_N (aO s c) ->
 exists gd, swCfg m (SwO P s c) -[tm]->+
   DthAt (S m) false gd (farS (FarO P)) /\
   Z.of_nat gd=minGap m+(Z.of_N (aO s c)-thrD m) /\ room_after m gd d.
Proof.
 intros D (A & B & C) Rich.
 destruct (paid_death m (aO s c) _ d (Fin_farS (FarO P) A) D Rich) as (gd & Go & G).
 exists gd. split;[exact (progress_trans _ _ _ _ (sweepO_pinch m P s c A B C) Go)|exact G].
Qed.
Lemma nonnegative_scale k : 0<=3*p4 k.
Proof. pose proof (four_pos k). lia. Qed.
End lin3e358_entry.

Module lin3e366_drop.
Import Individual62 lin3r_rules lin3r_round lin3k_phi lin3d25_train lin3w_wipe lin3e107_cfold lin3e136_gap lin3e51_wake lin3e50_btrain lin3e136_dv
 lin3e203_ret lin3e216_room lin3e213_train lin3e233_mark lin3e233_train lin3e233_middle lin3e233_word lin3e366_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition returnD q p I B :=
 (Z.of_nat (B+trainMass (S (S p))+14)+valueD p I+
  p4 (S (sizeD q p))-4*Z.of_nat (sizeD q p)+1)%Z.
Theorem train_return q p I X N h : scales3 q p -> lin3e233_middle.middle q I ->
 Rep (firstOdd q I) X N ->
 let z:=sizeD q p in let V:=valueD p I in
 (2*power z<=Z.of_nat h)%Z ->
 (0<=exitCost z V<=power z /\ Z.of_nat (remains z V h)=Z.of_nat h-exitCost z V)%Z /\
 forall l j r, exists y,
 (p4 (S z)<=Z.of_nat y /\ Z.of_nat y=returnD q p I (j+cl K1 [0] X+N.to_nat N)%nat)%Z /\
 cfgS (firstOdd q I) X l j ([S0]^^(N.to_nat N) *>
    trainR (dts (S (S p))) (Db *> [S0]^^h *> r)) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (end_train z (remains z V h) r).
Proof.
 intros H M R z V U. destruct (crossD _ _ _ H M) as (Paid & Step).
 set (b:=chargeD q p) in *. fold z V in Paid.
 assert (Q:2<=z) by (unfold z,sizeD,z3;destruct H;lia).
 pose proof (price_bound z V Q ltac:(lia)).
 split;[unfold remains;lia|]. intros l j r.
 destruct (lin3e136_ev.close_after _ (fun r=>trainR (dts (S (S p))) (Db *> r))
   (trainMass (S (S p))+14) KV z V b h X N Q ltac:(lia) ltac:(lia) Step R l j r)
   as (y & Price & Low & Path).
 exists y. split;[|exact Path]. cbn [clS firstOdd lin3e136_gap.tofs] in Price.
 unfold returnD. fold z V. lia.
Qed.
End lin3e366_drop.

Module lin3e370_initial.
Import lin3e35_kap lin3e20_zone lin3e209_supply lin3e223_place lin3e366_join lin3e366_train lin3e233_train lin3e359_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma wideD ka : upperP ka+5<=depthD ka /\ depthD ka<=upperP ka+upperP ka.
Proof.
 unfold depthD,sizeD,z3. rewrite upperSize. unfold spanD,next_size,end_size,tsize,upperP,Pnx,PK. lia.
Qed.
End lin3e370_initial.

Module lin3e371_tower.
Import lin3e35_kap lin3e20_zone lin3e209_supply lin3e223_place lin3e224_cross lin3e203_ret lin3e371_end lin3e371_drain lin3e366_join lin3e359_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition towerBudget ka d :=
 let z:=depthD ka in
 (power (next_size (P0K ka))+power z+power (throughD ka z)<=d)%Z.
Lemma tower_formula ka : 5*throughD ka (depthD ka)=29*next_size (P0K ka)+45.
Proof.
 pose proof (depth_formula ka). unfold throughD,endHeight,qHigh,upperP,Pnx,PK,next_size,end_size,tsize in *. lia.
Qed.
Local Opaque power P0K PK depthD.
End lin3e371_tower.

Module lin3e368_regular.
Import lin3e213_train lin3e35_kap lin3e36_res lin3e36_resK lin3e203_ret lin3e366_join lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition regularBudget ka d :=
 (power (next_size (P0K ka))+2*power (depthD ka)<=d)%Z.
Lemma budget_start ka d : regularBudget ka d ->
 (0<=d /\ power (next_size (P0K ka))<=d)%Z.
Proof.
 unfold regularBudget,power. rewrite <-!p4_eq.
 pose proof (four_pos (next_size (P0K ka)+3)).
 pose proof (four_pos (depthD ka+3)). lia.
Qed.
End lin3e368_regular.

Module lin3e473_tower.
Import lin3r_rules lin3e35_kap lin3e36_res lin3e216_room lin3e203_ret lin3e371_drain lin3e366_join lin3e359_end lin3e371_tower lin3e368_regular lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma enough_depth ka m : throughD ka (depthD ka)+3<=m ->
 regularBudget ka (3*p4 m) /\ towerBudget ka (3*p4 m).
Proof.
 intro H. pose proof (tower_formula ka). pose proof (lin3e366_join.depth_formula ka).
 unfold regularBudget,towerBudget,power. rewrite <-!p4_eq.
 pose proof (compare_p4 (next_size (P0K ka)+3) m ltac:(lia)).
 pose proof (compare_p4 (depthD ka+3) m ltac:(lia)).
 pose proof (compare_p4 (throughD ka (depthD ka)+3) m H). split;lia.
Qed.
Local Opaque p4 depthD throughD P0K.
End lin3e473_tower.

Module lin3e499_contact.
Import lin3r_rules lin3e20_zone lin3e212_merge lin3e216_room lin3e214_ceiling lin3e104_cst lin3e212_cost lin3e223_place
 lin3e224_cross lin3e224_merge lin3e38_fin lin3e225_short lin3e225_contact lin3e213_train lin3e213_contact lin3e498_band lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma short_band ka z d y :
 let q:=qHigh ka in
 (3<=ka)%nat -> (z+5<=q)%nat -> highBand ka d -> (4<=y)%nat -> Z.of_nat y<=120*p4 z ->
 let D:=upperDebt ka d y in
 p4 q<=2*D /\ 2*D<3*p4 q.
Proof.
 intros q K F (L & B & _) Y U D.
 replace (z+5)%nat with (S (S (S (S (S z))))) in F by lia.
 pose proof (compare_p4 _ _ F) as T. rewrite !fourS in T.
 unfold q in T |- *. rewrite high_eq in T |- *.
 apply (lin3e220_merge.contact_range (upperP ka) d y (szPL ka 1 K));[unfold lo2K in L;lia|unfold D02K in B;lia|exact Y|lia].
Qed.
Local Open Scope nat_scope.
Theorem contact_band ka z d y rho m l Xs X r :
 let q:=qHigh ka in
 let D:=upperDebt ka d y in let B:=upperMass ka d y in
 3<=ka -> z+5<=q -> highBand ka d -> highPaid ka d rho m ->
 4<=y -> (Z.of_nat y<=120*p4 z)%Z ->
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 holding (KE,[],q,value q D) B (highLeft l Xs X) r (highState ka l Xs X y r rho m).
Proof.
 intros q D B K Scale A H Y L.
 pose proof (short_band ka z d y K Scale A Y L) as R. fold q D in R.
 split;[exact R|]. destruct H as (J & E & M).
 unfold q,highState. rewrite high_eq in J |- *.
 exact (lin3e220_merge.paid_register _ d rho m y (highLeft l Xs X) r Y J E M).
Qed.
End lin3e499_contact.

Module lin3e499_train.
Import Individual62 lin3r_rules lin3e35_kap lin3e209_supply lin3e359_end lin3e366_join lin3e371_drain lin3e222_guard lin3e20_zone lin3e222_child
 lin3e223_place lin3e203_ret lin3e370_initial lin3e224_cross lin3e366_train lin3e233_train lin3e371_tower lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma saved_train ka y f d :
 towerBudget ka d ->
 (d-power (next_size (P0K ka))-power (depthD ka)<=Z.of_nat f)%Z ->
 (p4 (depthD ka)<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 (depthD ka))%Z ->
 smallTrain ka (depthD ka) y f.
Proof.
 intros Budget Far (L & Cap).
 pose proof (wideD ka) as (Z0 & _). unfold smallTrain. split.
 - unfold upperP,Pnx,PK in Z0. lia.
 - split;[unfold qHigh,depthD,sizeD,z3,above,spanD,next_size,end_size,tsize,upperP,Pnx,childWidth,PK;lia|].
   split;[exact L|]. split;[exact Cap|]. unfold towerBudget in Budget. clear - Budget Far. lia.
Qed.
End lin3e499_train.

Module lin3e372_price.
Import lin3e371_end lin3e214_end lin3e213_train lin3e213_contact lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma end_limit q z D B :
 (10<=z)%nat -> (z+5<=q<=2*z)%nat ->
 p4 q<=2*D -> Z.of_nat B<=256*p4 q ->
 endToken q z D B<=16*p4 (endHeight q z).
Proof.
 intros L Scale H M.
 pose proof (base_range q).
 pose proof (compare_p4 (S (S (S z))) q ltac:(lia)) as U. rewrite !fourS in U.
 pose proof (scale_square z L) as X.
 assert (A:1000<=p4 z) by nia.
 assert (Pos:0<=trainOut q z D).
 { unfold trainOut. pose proof (trv_formula z (value q D)). assert (V:p4 z<=value q D) by (unfold value;lia).
   pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 z) ltac:(lia) V). lia. }
 pose proof (lin3e213_train.mass_formula z).
 assert (K:1000*p4 q<=p4 (z+q)).
 { rewrite p4plus. apply Z.mul_le_mono_nonneg_r;lia. }
 unfold endToken,endHeight,endValue,dvValue. rewrite !fourS. lia.
Qed.
End lin3e372_price.

Module lin3e500_price.
Import lin3e216_room lin3e38_sz lin3e223_place lin3e224_cross lin3e38_fin lin3e225_short lin3e498_band lin3e499_contact lin3e372_price lin3e371_drain
 lin3e371_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma incoming_band ka d y :
 (3<=ka)%nat -> highBand ka d -> Z.of_nat y<=120*p4 (qHigh ka) ->
 Z.of_nat (upperMass ka d y)<=256*p4 (qHigh ka).
Proof.
 intros K (L & B & _) Y. rewrite high_eq in Y |- *.
 apply (lin3e220_merge.merged_bound (upperP ka) d y (regP2 ka K));[unfold lo2K in L;lia|unfold D02K in B;lia|exact Y].
Qed.
Theorem train_price ka z b y f :
 (4<=ka)%nat -> smallTrain ka z y f -> highBand ka b ->
 endToken (qHigh ka) z (upperDebt ka b y) (upperMass ka b y)<=16*p4 (throughD ka z).
Proof.
 intros H (Z0 & Q & Low & Cap & _) Guard.
 assert (K:(3<=ka)%nat) by lia.
 assert (Y:(4<=y)%nat).
 { pose proof (compare_p4 3 z ltac:(lia)) as B. change (64<=p4 z) in B. lia. }
 pose proof (short_band ka z b y K (proj1 Q) Guard Y Cap) as (D & _).
 exact (end_limit _ _ _ _ Z0 Q D (incoming_band ka b y K Guard
    ltac:(pose proof (compare_p4 z (qHigh ka) ltac:(lia));lia))).
Qed.
End lin3e500_price.

Module lin3e249_guard.
Import lin3e240_wake lin3e240_guard lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition scales5 q p := scales4 q p /\ 1024*p4 p<=p4 q.
Definition within5 q I := p4 q<=3*I /\ 16*I<=31*p4 q.
Theorem wake5_guards q p I : scales5 q p -> within5 q I ->
 8<=I /\ p4 q<=16*wakeV q p I /\ 3*wakeV q p I<=10*p4 q.
Proof.
 intros (H & L) M. destruct (wake_space _ _ H) as (A & B & D).
 unfold wakeV,wakeF,within5 in *. lia.
Qed.
End lin3e249_guard.

Module lin3e249_range.
Import lin3e240_wake lin3e213_train lin3e214_end lin3e240_train lin3e240_finish lin3e249_guard lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma train5_bounds q p I : scales5 q p -> within5 q I ->
 let J:=trainValue4 q p I in
 bres J=2%nat /\ p4 (p+q)<=32*J /\ 2*J<=7*p4 (p+q).
Proof.
 intros H M J.
 destruct (wake5_guards _ _ _ H M) as (_ & L & U). destruct H as (H & D).
 destruct (train_limits _ _ (wakeV q p I) H) as (_ & R & T).
 split;[exact R|]. rewrite p4plus. unfold J,trainValue4.
 pose proof (four_pos p). nia.
Qed.
End lin3e249_range.

Module lin3e373_cost.
Import lin3e223_place lin3e20_zone lin3e35_kap lin3e222_child lin3e233_mark lin3e233_train lin3e230_fire lin3e366_train lin3e373_return lin3e371_drain
 lin3e371_end lin3e224_cross lin3e366_join lin3e359_end lin3e209_supply lin3e222_guard.
Local Open Scope nat_scope.
Lemma scales_jump ka :
 scales3 (third ka) (throughD ka (depthD ka)-2).
Proof.
 unfold scales3,throughD,endHeight,qHigh,depthD,sizeD,z3,above,childWidth,
   spanD,next_size,end_size,tsize,third,upperP,Pnx,PK. lia.
Qed.
End lin3e373_cost.

Module lin3e308_factor.
Import lin3e224_class lin3e92_inv lin3e308_gate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem four_amounts ka i t : (3<=ka)%nat -> largeExp ka i t ->
 amount ka (i+2) (S t) = 1021*amount ka i t /\
 amount ka (i+4) (S t) = 256*1021*amount ka i t /\
 amount ka (i+6) (S (S t)) = 1021*256*1021*amount ka i t /\
 amount ka (i+8) (S (S t)) = 68317413376*amount ka i t.
Proof.
 intros K E. unfold largeExp in E.
 replace (i+8)%nat with (i+6+2)%nat by lia.
 replace (i+6)%nat with (i+4+2)%nat by lia.
 replace (i+4)%nat with (i+2+2)%nat by lia.
 rewrite (amount_two ka (i+2+2+2) (S (S t))), (amount_next ka (i+2+2) (S t)),
  (amount_two ka (i+2) (S t)), (amount_next ka i t); try (unfold expOK;lia).
Qed.
End lin3e308_factor.

Module lin3e308_test.
Import lin3e224_class lin3e83_law lin3e134_tok lin3e35_wok lin3e221_blocks lin3e223_cycle lin3e92_inv lin3e308_gate lin3e308_factor.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma four_valid ka i t : largeExp ka i t ->
 forall x y, (4*i+8*y<=4*x+8*t)%nat -> valOKh ka x (2+y).
Proof.
 unfold largeExp, valOKh, hK. destruct (Nat.odd ka);lia.
Qed.
Theorem gates_test ka i t : (3<=ka)%nat -> largeExp ka i t ->
 (gates ka i t <-> 160*1021*256*1021*amount ka i t < 2^pK ka).
Proof.
 intros K E. pose proof (four_valid ka i t E) as V.
 destruct (four_amounts ka i t K E) as (B & C & D & _).
 pose proof (V (i+4)%nat (S t) ltac:(lia)) as H.
 pose proof (lin3e92_inv.Yq_pos ka K i (2+t) ltac:(lia)
  (valOKh_exp ka K _ _ (V i t ltac:(lia)))) as P.
 change (0<amount ka i t) in P.
 unfold gates. rewrite !merge_amount by (try exact K;apply V;lia).
 unfold enables. rewrite (cross_Y ka K (i+4) (2+S t) ltac:(lia) (valOKh_exp ka K _ _ H)).
 fold (amount ka (i+4) (S t)). rewrite B,C,D.
 split.
 - intros (_ & _ & _ & L). lia.
 - intro L. split;[lia|]. split;[lia|]. split;[split;[exact H|lia]|lia].
Qed.
End lin3e308_test.

Module lin3e740_test.
Import lin3e82_word lin3e93_sweep lin3e206_toll lin3e714_reserve.
Local Open Scope nat_scope.
Local Opaque p4.
Definition paidEnd m u := (credit m<=p4 (u-16))%Z.

(* Back on a blank tail, the carried digit pays a full unit whenever
   the head slot exists, even if that digit was zero. *)
Lemma paid_exit r X k h q b s m :
 (1<=r)%Z -> (0<=X)%Z -> 64<=q ->
 paidEnd m q -> margin r X k h q b s ->
 exists Hd I,s=(k,Hd,q,I) /\ length Hd=h /\ hok Hd=true /\
  (12*Z.of_nat q+12<=I+hv Hd*p4 (S q))%Z /\
  (credit m+3*p4 (q-16)+4*Z.of_nat q+6 <=
   I+Z.of_nat h*p4 (S q) <= 2*p4 (S q))%Z.
Proof.
 intros R A Q C F. unfold paidEnd in C.
 destruct (lin3xs6_rel.margin_window r X k h q b s R A F) as (Hd & I & -> & L & H & W & M).
 pose proof (lin3xs6_rel.reserve_value X k q _ A Q M).
 pose proof (lin3e105_skel.p4S' q).
 exists Hd,I. split;[reflexivity|]. split;[exact L|]. split;[exact H|].
 assert (P:(0<=p4 (q-16))%Z) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 subst h. destruct (hok_cases _ H) as [->|[->| ->]];cbn [hv length] in *;lia.
Qed.
End lin3e740_test.

Module lin3e472_cost.
Import lin3b1_jump lin3e56_memo lin3e72_ind lin3e65_const lin3e22_chk lin3e35_kap.
Local Open Scope Z_scope.
Lemma upper_ek p x : EvEK p x<=7936*16^Z.of_nat p.
Proof.
 unfold EvEK.
 match goal with |- context [Z.of_N ?a] =>
  assert (0<=480*4^Z.of_nat p*Z.of_N a) by
   (repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia) end.
 pose proof (Z.pow_nonneg 16 (Z.of_nat p) ltac:(lia)). lia.
Qed.
Definition ceiling m :=
 let p:=lp (seqL m) in let q:=lp (seqL (S m)) in let t:=P0K (S (S m)+2) in
 5*(4^(2*Z.of_nat p+6))^2+16*4^Z.of_nat q+178*aL (S (S m))+53+
 20*4^Z.of_nat t+7936*16^Z.of_nat q+6*Z.of_nat q+20+
 3*4^(2*Z.of_nat t+2).
Lemma lbound p : Z.of_N (LpN p)<=2*4^Z.of_nat p.
Proof.
 pose proof (lin3e123_chk.LpF_Z p) as E. rewrite lin3e0_fastphi.LpF_eq in E.
 pose proof (Z.pow_nonneg 4 (Z.of_nat p) ltac:(lia)). lia.
Qed.
End lin3e472_cost.

Module lin3e742_upper.
Import lin3e16_child lin3e56_memo lin3e72_ind lin3e84_seq lin3e69_lci lin3e196_num lin3e206_toll lin3e197_dash lin3e91_chain lin3e35_kap lin3e93_sweep
 lin3e472_cost.
Local Open Scope Z_scope.
Lemma all_credit m : credit m<=ceiling m.
Proof.
 pose proof (proj2 (both_tA m)) as A.
 pose proof (upper_ek (lp (seqL (S m))) (lin3e23_end.x0N (S (S m)+2))).
 pose proof (lbound (lp (seqL (S m)))). pose proof (lbound (P0K (S (S m)+2))).
 unfold credit,ceiling,thrD,cFS,LN_,wide. rewrite roomNeed_eq,p4_eq.
 unfold scale,lin3e16_child.FF in A.
 replace (Z.of_nat (2*lp (seqL m)+4+2)) with (2*Z.of_nat (lp (seqL m))+6) in A by lia.
 replace (Z.of_nat (S (2*P0K (S (S m)+2)+1))) with (2*Z.of_nat (P0K (S (S m)+2))+2) by lia.
 pose proof (Z.pow_nonneg (4^(2*Z.of_nat (lp (seqL m))+6)) 2
   (Z.pow_nonneg 4 _ ltac:(lia))). lia.
Qed.
End lin3e742_upper.

Module lin3e365_bound.
Import Individual62 lin3e35_kap lin3e36_res lin3e208_value lin3e209_supply lin3e216_room lin3e213_train lin3e214_end lin3e20_zone
 lin3e359_end lin3e360_pair lin3e360_gap lin3e213_pair lin3e38_l1c lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma available ka v : (3<=ka)%nat ->
 let q:=next_size (P0K ka) in let z:=sizeM ka in
 Z.of_nat v<=3*p4 (S q) -> Z.of_nat v<=p4 z*p4 z.
Proof.
 intros H q z V. rewrite <-p4plus.
 pose proof (compare_p4 (S (S q)) (z+z)
  ltac:(unfold q,z,sizeM,PEof,PK,next_size,end_size,tsize;lia)) as T.
 rewrite fourS in T. pose proof (four_pos (S q)). lia.
Qed.
End lin3e365_bound.

Module lin3e239_cells.
Import lin3t_round lin3b1_jump lin3e9_inv lin3e16_child lin3d31_orbit.
Local Open Scope Z_scope.
Lemma odd_cells q s : Z.of_nat (cellsFN (FO q t1) s)=cO q s+1.
Proof. rewrite cellsO. unfold cO. rewrite <-phiO_N. lia. Qed.
End lin3e239_cells.

Module lin3e370_limit.
Import Individual62 lin3e216_room lin3e213_train lin3e233_mark lin3e233_train lin3e366_train lin3e366_drop lin3e233_middle lin3e38_lvk lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma return_limit q p I amount :
 scales3 q p -> lin3e233_middle.middle q I -> Z.of_nat amount<=12*p4 q ->
 returnD q p I amount<=120*p4 (sizeD q p).
Proof.
 intros A M J.
 destruct (crossD _ _ _ A M) as ((_ & B) & _).
 set (z:=sizeD q p) in *. destruct A as (L & T).
 pose proof (lin3e213_train.mass_formula (S (S p))) as F.
 pose proof (compare_p4 (S (S p)) q ltac:(lia)).
 pose proof (compare_p4 q z ltac:(unfold z,sizeD,z3;lia)).
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as U. rewrite <-p4_eq in U.
 unfold returnD. fold z. rewrite fourS in B |- *.
 lia.
Qed.
End lin3e370_limit.

Module lin3e370_mass.
Import Individual62 lin3e36_res.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cancel_large a r o e w :
 ((a+1)*r+o-3-(a*r+e)+(w-4)) = r+(o-e)+w-7.
Proof. ring. Qed.
End lin3e370_mass.

Module lin3e372_range.
Import lin3e223_place lin3e221_loop lin3e224_cross lin3e371_drain lin3e371_end lin3e213_train lin3e216_room lin3e366_join lin3e359_end lin3e35_kap
 lin3e20_zone lin3e209_supply lin3e233_train lin3e222_child lin3e222_guard lin3e366_train lin3e226_space lin3e226_train lin3e225_path lin3e218_return
 lin3e217_train lin3e201_apply lin3e197_dash lin3e230_fire lin3e93_sweep.
Local Open Scope nat_scope.
Definition shortScale n e :=
 let ka:=level n in exitSize n<=e /\ e+3<=third ka.
Lemma regular_scale n : shortScale n (throughD (level n) (depthD (level n))).
Proof.
 pose proof (proj1 (proj2 (older_sizes n))) as D.
 pose proof (proj1 (proj2 (lin3e201_apply.sizes n))) as S0a.
 unfold lin3e197_dash.wide in S0a.
 unfold shortScale,exitSize,trainExit,childP,depth,third,throughD,endHeight,
   depthD,sizeD,z3,above,childWidth,spanD,next_size,end_size,tsize,qHigh,upperP,Pnx,PK,level. lia.
Qed.
Local Open Scope Z_scope.
Lemma scale_sep n e : shortScale n e ->
 let ka:=level n in
 2*(16*p4 e+32*p4 (upperP ka))<p4 (third ka).
Proof.
 intros (B & J) ka.
 assert (R:(S (S (upperP ka))<=e)%nat) by (unfold exitSize,trainExit,qHigh in B;unfold ka;lia).
 pose proof (compare_p4 (S (S (S e))) (third ka) ltac:(fold ka in J;lia)) as L.
 pose proof (compare_p4 _ _ R) as M.
 rewrite !fourS in L. rewrite !fourS in M. pose proof (four_pos (upperP ka)). lia.
Qed.
Local Opaque upperP.
End lin3e372_range.

Module lin3e367_join.
Import lin3e216_room lin3e223_place lin3e366_join lin3e366_train lin3e233_train lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma return_room ka y : (p4 (S (depthD ka))<=Z.of_nat y)%Z ->
 (3*p4 (upperP ka)<=Z.of_N (N.of_nat y))%Z.
Proof.
 intro H. pose proof (compare_p4 (upperP ka) (depthD ka)
   ltac:(unfold depthD,sizeD,z3;rewrite upperSize;lia)) as A.
 pose proof (four_pos (upperP ka)). rewrite fourS in H. lia.
Qed.
Local Opaque lin3e93_sweep.p4.
End lin3e367_join.

Module lin3e490_post.
Import Individual62 lin3r_round lin3w_wipe lin3e9_inv lin3e360_open lin3e366_join lin3e494_front lin3e203_ret.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition post_saved m R y f :=
 let ka:=S m+2 in
 lin3w_wipe.CHr (ls (from_index m 12) (btoks (stripe ka 10 1))) [2;y] [Tp] (end_train (depthD ka) f R).
End lin3e490_post.

Module lin3e491_fund.
Import Individual62 lin3r_rules lin3e35_kap lin3e35_cst lin3e17_law lin3e216_room lin3e213_train lin3e92_inv lin3e92_crossz lin3e480_prices lin3e134_tok
 lin3e20_zone lin3e223_token lin3e223_place lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma paid_range ka y z :
 (4<=ka)%nat -> (upperP ka+5<=z)%nat ->
 p4 (S z)<=Z.of_nat y<=120*p4 z ->
 let w:=lowerGap ka 12 1 (N.of_nat y) in 2*p4 z<=Z.of_nat w<=120*p4 z.
Proof.
 intros K H (L & U) w.
 pose proof (compare_p4 (upperP ka) z ltac:(lia)).
 pose proof (four_pos (upperP ka)). rewrite fourS in L.
 pose proof (linear_price ka 12 3 K ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia)) as (C & _).
 pose proof (capK_big ka ltac:(lia)).
 destruct (remT_range ka ltac:(lia) 12 3 ltac:(lia) ltac:(unfold expOK;lia) C) as (G & _).
 pose proof (compare_p4 (S (S (S (PK ka)))) z ltac:(unfold upperP,Pnx in H;lia)) as A.
 rewrite !fourS in A. pose proof (lin3e17_law.LpN_Z (PK ka)) as T.
 rewrite <-p4_eq,fourS in T.
 pose proof (tok_div3 ka ltac:(lia) 12 3 ltac:(lia) ltac:(unfold expOK;lia)) as D.
 rewrite KR_K in D by lia.
 unfold w,lowerGap. change (2+1)%nat with 3%nat. lia.
Qed.
Local Open Scope nat_scope.
End lin3e491_fund.

Module lin3e498_merge.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e212_merge lin3e9_unit lin3e9_inv lin3e222_child lin3e223_place lin3e223_lower Znumtheory
 Zpow_facts lin3e17_valb lin3e224_cross lin3e498_band lin3e498_cross lin3e224_merge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem moving_merge ka l Xs s n g y r h k c :
 3<=ka -> (s<=2*LpN (above ka))%N -> 4100<=y ->
 let d:=(Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s))%Z in
 highBand ka d -> (d mod mZ h=c)%Z -> highWindow ka h k c ->
 exists rho m, highPaid ka d rho m /\
 ascent ka l Xs s n g (nextRear ka y r) -[tm]->+
 highState ka l Xs (bigToken s n) y r rho m.
Proof.
 intros K T Y d A C HW. unfold d in A,C |- *. rewrite upperSize in T,A,C |- *.
 set (G:=N.of_nat (afterChild ka g)).
 replace (Z.of_nat (afterChild ka g)) with (Z.of_N G) in A,C |- * by (unfold G;lia).
 destruct (window_cross ka s n G h k c K T A C HW) as (s1 & n1 & rho & m & (_ & _ & X) & M & H).
 exists rho,m. split;[exact H|].
 set (L:=ls l (btoks Xs)).
 specialize (X L (trainS (upperP ka) (N.of_nat y) r)).
 destruct (lin3e17_valb.mergeB_ok _ _ _ _ _ _ _ _ (N.of_nat y)
    (ls L (btoks [bigToken s n])) r M ltac:(clear - Y;lia)) as (_ & _ & Run).
 replace (N.to_nat (N.of_nat y-4)) with (y-4) in Run by lia.
 assert (E:N.to_nat (bigSix ka)=6*Lp (upperP ka)).
 { unfold bigSix. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia. }
 cbn [trailR] in X. rewrite E in X.
 unfold G in X. rewrite Nat2N.id,lin3d31_orbit.phiO_N in X.
 unfold ascent,nextRear. rewrite upperSize.
 exact (evstep_progress_trans _ _ _ _ X Run).
Qed.
End lin3e498_merge.

Module lin3e483_join.
Import lin3e203_ret lin3r_rules lin3r_round lin3e35_kap lin3e36_res lin3e137_cnt lin3e205_turn lin3e197_span lin3e360_gap lin3e360_pair
 lin3k_phi lin3e17_val lin3e494_front lin3e212_merge lin3e486_front lin3e115_entry lin3e480_prices lin3e484_both lin3e486_align lin3e92_inv lin3e9_unit lin3e213_train lin3e93_sweep lin3e360_open
 lin3e205_pair lin3e205_arrival lin3e360_lower lin3e9_inv lin3e484_cash lin3e484_pre lin3e51_blife lin3e136_gap lin3e216_room lin3c3_marker.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The first pair has enough space to close a long train.  The next pair
   reaches the same point with the shorter gap used for a collision. *)
Lemma initial_gap ka i v :
 3<=ka -> i<=S (i0K ka) -> (64*p4 (baseE ka)<=Z.of_nat v)%Z ->
 exists b, Z.of_nat b=leftE ka i v /\ b<=v /\
 (16*p4 (baseE ka)<=Z.of_nat b /\ Z.of_nat v<=Z.of_nat b+16*p4 (baseE ka))%Z /\
 paid_gap ka i v (Bgap (PK ka)+b).
Proof.
 intros K J V. set (q:=baseE ka) in *.
 assert (Q:2<=q) by (unfold q,baseE;lia).
 set (b:=Z.to_nat (leftE ka i v)).
 assert (B:(Z.of_nat b=leftE ka i v /\ Z.of_nat b<=Z.of_nat v /\
      16*p4 q<=Z.of_nat b /\ Z.of_nat v<=Z.of_nat b+16*p4 q)%Z).
 { pose proof (initial_value ka i K J) as A. fold q in A.
   pose proof (offset_bounds ka i K J) as T.
   pose proof (compare_p4 (S (P0K ka)) q ltac:(unfold q,baseE;lia)) as M.
   pose proof (p4_Lp (q-1)) as L. replace (S (q-1)) with q in L by lia.
   pose proof (four_pos (P0K ka)). rewrite fourS in A,T,M.
   unfold b,leftE,exitCost. fold q. rewrite fourS. lia. }
 exists b. split;[exact (proj1 B)|]. split;[lia|]. split;[tauto|].
 pose proof (old_offset ka i K). pose proof (old_backoff ka i K J).
 pose proof (back_cost q Q).
 pose proof (proj2 (closing_gap (q-1) ltac:(lia))) as G. rewrite UKg_W0 in G by lia.
 replace (PK ka) with (q-1) by (unfold q,baseE,PK;lia).
 unfold paid_gap. unfold leftE,exitCost in B. unfold q in *. lia.
Qed.
(* Closing the first pair leaves an ordinary placement, with an
   empty stripe and the entire rear still available. *)
Theorem first_placement m i v :
 let ka:=S m+2 in
 4<=ka -> i<=S (i0K ka) -> i+2<=cntA m false -> (64*p4 (baseE ka)<=Z.of_nat v)%Z ->
 exists b, Z.of_nat b=leftE ka i v /\ b<=v /\
 (16*p4 (baseE ka)<=Z.of_nat b /\ Z.of_nat v<=Z.of_nat b+16*p4 (baseE ka))%Z /\
 forall r, lin3w_wipe.CHr (from_index m i) [2;v] [Tp] r -[tm]->+
 placed ka i 0 (from_index m (i+2)) b (mk6 *> r).
Proof.
 intros ka K J N V. assert (H:3<=ka) by lia.
 assert (I:i+2<=12*ka) by (unfold i0K in J;pose proof (Nat.Div0.mul_div_le ka 2);lia).
 destruct (initial_gap ka i v H J V) as (b & E & B & Bound & Pay).
 exists b. split;[exact E|]. split;[exact B|]. split;[exact Bound|].
 intros r. rewrite pair_at by lia. set (l:=from_index m (i+2)).
 pose proof (wipe_at ka i v _ l r K (fits_strip ka i K ltac:(lia)) Pay) as First.
 eapply progress_evstep_trans;[apply bare_rear;[pose proof (four_pos (baseE ka));lia|exact First]|].
 pose proof (close_one (PK ka) b (ls l [2;Z.to_nat (amount ka i)]) (mk6 *> r) ltac:(unfold PK;lia)) as Close.
 cbn [last_train] in Close. rewrite dts_train in Close by (unfold PK;lia).
 unfold placed,walkS,trainS. change (stripe ka i 0) with [Z.to_N (amount ka i)].
 cbn [btoks flat_map app]. rewrite !Nat2N.id,Z_N_nat.
 replace (6*Lp (PK ka)+2) with (S (S (6*Lp (PK ka)))) by lia. exact Close.
Qed.
End lin3e483_join.

Module lin3e491_mass.
Import Individual62 lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e17_law lin3e190_merge lin3e216_room lin3e213_train lin3e20_zone
 lin3e115_entry lin3e92_inv lin3e222_child lin3e222_guard lin3e220_merge lin3e213_pair lin3e104_cst lin3e38_lvk lin3e214_ceiling lin3e239_cells
 lin3e39_sz lin3e222_values lin3e220_choice lin3e16_child lin3e370_mass lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma ascent_band ka i w s n G : (3<=ka)%nat ->
 bandR ka i 3=true -> 0<=signedM ka i 3 w ->
 childNumbers ka i 3 w s n -> Z.of_N G<=p4 (above ka) ->
 Z.of_nat (mass (FO (above ka) t1) s (N.to_nat n) (N.to_nat G))<=12*p4 (above ka).
Proof.
 intros H R D (_ & _ & M) B.
 unfold bandR in R. apply Z.leb_le in R.
 set (p:=PK ka) in *.
 assert (K:(5<=p)%nat) by (unfold p,PK;pose proof (PZ ka H);pose proof (lZ ka H);lia).
 pose proof (tight_ceiling p (szPL ka 0 H) (remT ka i 3) K ltac:(lia)) as U.
 change (4*billM ka i 3<5*4^Z.of_nat (sizeM ka)) in U.
 unfold signedM in D. rewrite <-p4_eq in U,R.
 pose proof (OGPE_R p (proj1 (szPL ka 0 H))) as E.
 pose proof (lin3e17_law.LpN_Z p) as L. rewrite <-p4_eq,fourS in L.
 pose proof (compare_p4 p (above ka) ltac:(unfold above,childWidth,p;lia)).
 pose proof (compare_p4 (sizeM ka) (above ka) ltac:(unfold above,childWidth,sizeM,PEof;lia)).
 pose proof (compare_p4 (childWidth ka+2) (above ka) ltac:(unfold above;lia)) as F.
 rewrite p4_eq in F at 1. fold (FF (childWidth ka)) in F.
 pose proof (lin3e38_lvk.p4_lin (above ka) ltac:(unfold above,childWidth;lia)) as V. rewrite <-p4_eq in V.
 assert (P:(childWidth ka<=above ka)%nat) by (unfold above;lia).
 unfold childMass3,gainM,psiIn in M. fold p in M.
 rewrite cancel_large,E in M.
 unfold mass. rewrite !Nat2Z.inj_add,odd_cells. rewrite lin3e16_child.cellsFN_O in M.
 assert (T:(p<=above ka)%nat) by (unfold above,childWidth,p;lia).
 pose proof (compare_p4 (S p) (above ka) ltac:(unfold above,childWidth,p;lia)) as Q. rewrite fourS in Q. lia.
Qed.
End lin3e491_mass.

Module lin3e607_parent.
Import Individual62 lin3e407_stack lin3e137_cnt lin3e16_res lin3e197_bounds lin3e197_dash lin3e197_guard lin3e197_span lin3e204_end lin3e328_base
 lin3e356_parent lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind lin3e196_born.
Local Open Scope nat_scope.
Theorem initial_parent m gd R d lim src :
 let ka:=S m+2 in let p:=P0K ka in
 (0<=d)%Z -> (forall c, c<=4 -> (lin3e197_span.toll p (left_gap ka 0 c)+d<=Z.of_nat gd)%Z) ->
 (Z.of_nat gd<=fst lim /\ Z.of_nat gd mod 4=snd lim)%Z ->
 src = DthAt m false gd R ->
 regular_window_tag m R d lim src.
Proof.
 intros ka p D Room Top Start.
 destruct (exit_base m false) as (X & n & c & x & Z & j & O & Run).
 pose proof O as ((_ & _ & _ & _ & C) & Drop & Spec).
 assert (A:3<=ka) by (unfold ka;lia).
 pose proof (enabled ka 0 c A ltac:(lia) C) as P.
 set (l:=resN (Lres m) (List.map (lin3e78_old.chk ka) (seq 2 (cntA m false-2)))).
 specialize (Room c C).
 destruct (parent_return p (left_gap ka 0 c) Z j gd x _ (3+n) l R P Spec Drop (frame_safe X)
  ltac:(clear - D Room;lia)) as (y & Y & Path).
 pose proof (wide_floor _ _ P) as U. fold p in U.
 assert (Far:far_enough ka y).
 { pose proof (PZ ka A). pose proof (lZ ka A). apply far_large with (wide p).
   - unfold p,wide,PbK. lia.
   - unfold top_exit in Y. clear - U Y. unfold wide in *. lia. }
 set (g:=Z.to_nat (Z.of_nat gd-lin3e197_span.toll p (left_gap ka 0 c))).
 destruct (parent_sum ka 0 X n c x Z j y A ltac:(lia) O Far l (lin3e197_span.behind (wide p) g R))
   as (u & B & Lo & Back).
 exists c,x,y,u,g. split;[exact C|]. split;[exact Drop|].
 split;[exact Y|]. split;[exact (conj Lo B)|].
 pose proof (toll_floor _ _ P) as Toll. fold p in Toll.
 pose proof (toll_mod p (left_gap ka 0 c)) as Zero.
 split;[unfold tagged,g;clear - D Room Toll Top Zero;lia|].
 rewrite Start.
 eapply progress_trans;[exact (Run gd R)|].
 eapply progress_evstep_trans;[|exact Back].
 exact Path.
Qed.
End lin3e607_parent.

Module lin3e618_low.
Import lin3e221_loop lin3e93_sweep lin3e91_chain lin3e213_train lin3e35_kap lin3e136_gap lin3e216_room lin3e197_guard.
Local Open Scope nat_scope.
Local Opaque p4 minGap thrD P0K.
Lemma small_offset m q :
 S (P0K (level m))<=q -> (minGap m-thrD m<=p4 (S q))%Z.
Proof.
 intro H. pose proof (proj2 (range0 m)) as B. pose proof (threshold_positive m).
 pose proof (p4_Lp (P0K (level m))) as A.
 pose proof (compare_p4 (S (S (P0K (level m)))) (S q) ltac:(lia)) as U.
 rewrite fourS in U. fold (level m) in B. lia.
Qed.
End lin3e618_low.
