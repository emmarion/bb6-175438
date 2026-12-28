(* 64 former files, each a module of its old name. *)
From L3 Require lin3e224_bounds.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late e0_to_e0_fastphi e101_to_e106_link
 e101_to_i18_meter e108_to_xv8_fall e112_to_e216_room e115_to_e211_gate e121_to_e202_path e126_to_e402_gate e12_to_e12_place e131_to_f79_base
 e133_to_e240_wake e134_to_i06_rear e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e201_to_e203_parent
 e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e22_to_e57_ev e25_to_e67_next e28_to_e28_merge e33_to_e509_amount
 e35_to_e702_origin e360_to_e496_extra e361_to_h04_return e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e50_to_e87_run e51_to_e107_sweep e54_to_e90_res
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
 lin3e240_wake lin3e93_sweep lin3r_round lin3t_round lin3e90_dig lin3e126_foldz lin3e213_train.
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
 refine (wake_even [0] q I (N.of_nat (6*Lp p)) Y far beh _ _ _ _ EO EB
   (fun _ => eq_refl) _ C _).
 - rewrite Nat2N.id. exact WK.
 - destruct (fuel_bounds _ _ _ A M) as (U & _ & D & _ & L).
   unfold fuel in *. unfold wakeF,lval. cbn [hv].
   replace (2*Z.of_nat q+1)%Z with (Z.of_nat (2*q+1)) by lia.
   rewrite mk2_Z. pose proof (four_pos q). change (Z.of_nat 0) with 0%Z.
   repeat match goal with |- context[(?x <=? ?y)%Z] =>
     rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end.
   replace (Z.of_N (N.of_nat (6*Lp p))-3)%Z with (Z.of_nat (6*Lp p-3)) by lia. reflexivity.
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
Import lin3e17_val lin3t_round lin3b1_jump lin3e212_merge lin3e20_asc lin3e9_unit lin3e9_inv lin3e223_place Znumtheory Zpow_facts lin3e38_fin lin3e12_inv2
 lin3e17_valb lin3e224_cross lin3e498_band lin3e28_merge.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition highWindow ka h k c :=
 Wok2 (upperP ka) h c=true /\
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
 lin3e233_middle lin3e233_word lin3e292_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition sizeD q p := 3+z3 q p.
Definition chargeD q p := 32*z3 q p+72.
Definition valueD p I := (64*train3 p I+152)%Z.
Lemma crossed_residue p I b :
 bres (valueD p I-Z.of_nat b)=b mod 4.
Proof.
 unfold bres,valueD. pose proof (Nat.div_mod b 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound b 4 ltac:(lia)). lia.
Qed.
Theorem crossD q p I : scales3 q p -> lin3e233_middle.middle q I ->
 let z:=sizeD q p in let b:=chargeD q p in
 (Z.of_nat b+12*Z.of_nat z<=valueD p I /\ valueD p I<=p4 (S z) /\
   Z.of_nat b<=power z)%Z /\
 vobjX (firstOdd q I) (OT (dtsN (S (S p))) (N.of_nat b)) =
 Some (KV,[0],z,(valueD p I-Z.of_nat b)%Z).
Proof.
 intros S1 M z b.
 destruct (train3_range _ _ _ S1 M) as (R & L & U).
 assert (J:5<=z3 q p) by (unfold z3;destruct S1;lia).
 pose proof (lin3e38_lvk.p4_lin (z3 q p) J) as T.
 rewrite <-p4_eq in T.
 assert (Y:p4 (S z)=(256*p4 (z3 q p))%Z).
 { unfold z,sizeD. change (p4 (S (S (S (S (z3 q p)))))=(256*p4 (z3 q p))%Z).
   rewrite !fourS. ring. }
 pose proof (compare_p4 (S z) (z+3) ltac:(lia)) as A. rewrite (p4_eq (z+3)) in A.
 split.
 - unfold power,valueD,b,chargeD,z,sizeD in *. lia.
 - cbn [vobjX vobj]. rewrite (sweep3 _ _ _ S1 M).
   pose proof (proj1 (finish_guard true [0] (z3 q p) _ R ltac:(lia))) as Exit.
   exact Exit.
Qed.
End lin3e366_train.

Module lin3e361_join.
Import Individual62 lin3e35_kap lin3e36_res lin3c3_marker lin3e360_open lin3e83_law lin3e361_zero lin3e359_end lin3e359_return.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition stack8 m Fb R a g b h :=
 let ka:=S m+2 in let p:=P0K ka in
 stackE (PK ka) g b (from_index m Fb 8) [2;Z.to_nat (tok1 ka (i0K ka+a))]
    (mk6 *> trainE (next_size p) h R).
End lin3e361_join.

Module lin3e362_room.
Import Individual62 lin3e35_kap lin3e36_res lin3m2_ahalf lin3c3_marker lin3e361_end lin3e361_zero lin3e359_return lin3e359_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition frozen10 m R g b h :=
 let ka:=S m+2 in let q:=PK ka in
 WOv (sizeE q) *> [S0]^^(remainE q g b) *> mk6 *> trainE (next_size (P0K ka)) h R.
End lin3e362_room.

Module lin3e360_price.
Import Individual62 lin3e35_kap lin3e36_res lin3e196_born lin3e17_law lin3e38_lvk lin3e36_resK lin3e89_arr lin3e89_pop lin3e210_pair lin3e213_train
 lin3e360_gap lin3e360_pair lin3e89_climb lin3e115_entry lin3e360_limit lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma place_floor ka nn a :
 (3<=ka)%nat -> fitsK ka nn -> (a+2<=nn)%nat ->
 13*p4 (baseE ka)<=2*C0K ka a.
Proof.
 intros H F A.
 destruct (pair_facts _ _ _ H F A) as (_ & _ & _ & _ & _ & M & _).
 assert (K:30*KzK ka a+13<=7*fZ ka) by (unfold fZ;lia).
 assert (S1:fZ ka * fZ ka=4*p4 (baseE ka)).
 { rewrite fZ_pow by exact H. rewrite <-Z.pow_add_r by lia. rewrite <-fourS,p4_eq.
   unfold baseE. f_equal. lia. }
 assert (P:0<=fZ ka) by (rewrite fZ_pow by exact H;apply Z.pow_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (fZ ka) P K) as B.
 assert (C:60*p4 (baseE ka)<=bA15 ka a).
 { unfold bA15,pZ. rewrite Z.mul_add_distr_l in B. rewrite Z.mul_assoc in B.
   rewrite (Z.mul_comm (fZ ka) 30),<-Z.mul_assoc in B.
   rewrite (Z.mul_assoc (fZ ka) 7), (Z.mul_comm (fZ ka) 7),<-Z.mul_assoc in B. lia. }
 pose proof (lin3e17_law.LpN_Z (PK ka)) as T. rewrite <-p4_eq in T.
 replace (S (PK ka)) with (baseE ka) in T by (unfold baseE,PK;lia).
 pose proof (lin3e38_lvk.p4_lin (baseE ka) ltac:(unfold baseE;unfold P0K;lia)) as L. rewrite <-p4_eq in L.
 unfold C0K.
 assert (Q:Z.of_nat (PK ka)+1=Z.of_nat (baseE ka)) by (unfold PK,baseE;lia). lia.
Qed.
Lemma no_full_place ka nn i a c y :
 (3<=ka)%nat -> (i<=i0K ka)%nat -> fitsK ka nn -> (a+2<=nn)%nat ->
 birth_cost (P0K ka) c -> Z.of_nat y=sentE ka i c ->
 4*Z.of_nat (gapNext ka a y)+p4 (baseE ka)<=4*C0K ka a.
Proof.
 intros H J F A B Y. pose proof (token_cap ka i c H J B).
 pose proof (place_floor _ _ _ H F A).
 pose proof (four_pos (baseE ka)).
 unfold gapNext,roomK,gZ,pZ. lia.
Qed.
End lin3e360_price.

Module lin3e360_drop.
Import Individual62 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e35_cst lin3e196_born lin3c3_marker lin3e36_resK
 lin3e89_pop lin3e210_pair lin3e12_place lin3e213_train lin3e360_gap lin3e360_pair lin3e89_climb lin3e115_entry lin3e360_price lin3e9_unit
 lin3e360_head lin3e83_law lin3e108_end lin3s3_fdesc lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition freshAt ka a l g R :=
 cfgR (ls l [2;Z.to_nat (tok1 ka (i0K ka+a))]) 2
  (lin3k_phi.enc (phiO (PK ka) (2*Lp (PK ka)-2)))
  (tc t1 *> [S0]^^g *> mk6 *> R).
Theorem one_paid ka nn i a c y :
 3<=ka -> i<=i0K ka -> i+2=i0K ka+a ->
 fitsK ka nn -> a+2<=nn -> birth_cost (P0K ka) c -> c<=4 ->
 Z.of_nat y=sentE ka i c ->
 (Z.of_nat (gapNext ka a y)=sentE ka i c-2-roomK ka a)%Z ->
 exists g, Z.of_nat g=creditA ka i a c /\
 (25000*p4 (P0K ka)<=Z.of_nat g /\
   p4 (baseE ka)<=4*(UKg (PK ka)-Z.of_nat g))%Z /\
 placeB (PK ka) (Z.to_N (sA ka a)) (N.of_nat (gapNext ka a y))=None /\
 forall l R, atNext ka a y l R -[tm]->* freshAt ka a l g R.
Proof.
 intros H J I F A B C Y Gap.
 pose proof (first_paid _ _ _ _ _ H J I F A C) as L.
 pose proof (no_full_place _ _ _ _ _ _ H J F A B Y) as U.
 destruct (arr_vals ka nn a H F A) as (s & n & Es & En & W & P & T).
 pose proof (four_pos (P0K ka)). pose proof (four_pos (baseE ka)).
 set (G:=N.of_nat (gapNext ka a y)).
 set (cost:=bOf (S (PK ka)) s) in *.
 assert (D:(cost<=G)%N) by (unfold G;unfold creditA in L;lia).
 set (g:=N.to_nat (G-cost)).
 assert (E:Z.of_nat g=creditA ka i a c) by (unfold g,G,creditA;unfold G in D;lia).
 assert (K:(p4 (baseE ka)<=4*(UKg (PK ka)-Z.of_nat g))%Z).
 { rewrite UKg_C, (UoP_K _ H),(KdP_K _ H). unfold C0K in U. unfold creditA in E. lia. }
 exists g. split;[exact E|]. split;[split;[lia|exact K]|].
 split.
 - unfold placeB. rewrite Es,N2Z.id. fold G cost.
   rewrite (proj2 (N.leb_le _ _) W),(proj2 (N.leb_le _ _) D). cbn [andb].
   rewrite UKg_C in K. unfold g in K.
   destruct (0 <=? Z.of_N (G-cost)-lin3d25_window.UoN (PK ka)-lin3s6_kd.KdC (PK ka))%Z eqn:Eq;[apply Z.leb_le in Eq;lia|reflexivity].
 - intros l R. unfold atNext,freshAt.
   rewrite Es,En,<-T.
   replace (2*P0K ka+3) with (S (PK ka)) by (unfold PK;lia).
   replace (Z.to_nat (Z.of_N n)) with (N.to_nat n) by lia.
   replace (Z.to_nat (Z.of_N s)) with (N.to_nat s) by lia.
   replace (Z.to_nat (Z.of_N (6+3*s+n))) with (6+3*N.to_nat s+N.to_nat n) by lia.
   pose proof (flevel_bOf (S (PK ka)) s G ltac:(unfold PK;lia) D) as Step.
   pose proof (proj2 (flevel_spec (S (PK ka)) t1 s G cost l (N.to_nat n) (mk6 *> R) (or_intror eq_refl)
     ltac:(unfold PK;lia) W Step)) as Run.
   replace (S (PK ka)-1) with (PK ka) in Run by lia.
   unfold G in Run. rewrite Nat2N.id in Run. exact Run.
Qed.
End lin3e360_drop.

Module lin3e361_price.
Import Individual62 lin3e21_res lin3e35_kap lin3e36_res lin3e36_resK lin3e89_arr lin3e213_train lin3e89_climb lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma step_k ka a : (3<=ka)%nat -> 4*KzK ka a<=KzK ka (S a).
Proof.
 intro H. pose proof (gk_GK ka H (i0K ka+a) 1) as A. cbn [gk] in A.
 replace (i0K ka+a+1)%nat with (i0K ka+S a)%nat in A by lia.
 apply (f_equal Z.of_N) in A. rewrite N2Z.inj_add,N2Z.inj_mul in A.
 change (Z.of_N 16) with 16 in A. unfold KzK,dZK,pZ,gZ. lia.
Qed.
Lemma head_price ka nn a :
 (3<=ka)%nat -> fitsK ka nn -> (a+4<=nn)%nat ->
 23*p4 (2*P0K ka+3)<=4*(bA15 ka a/15).
Proof.
 intros H F A.
 destruct (pair_facts ka nn (S (S a)) H F ltac:(lia)) as (_ & _ & _ & _ & _ & M & _).
 pose proof (step_k ka a H). pose proof (step_k ka (S a) H).
 assert (K:16*(30*KzK ka a)<=7*fZ ka) by (unfold fZ;pose proof (Z.square_nonneg (wZ ka));unfold Z.square in *;lia).
 assert (S1:fZ ka * fZ ka=4*p4 (2*P0K ka+3)).
 { rewrite fZ_pow by exact H. rewrite <-Z.pow_add_r by lia. rewrite <-fourS,p4_eq.
   f_equal. lia. }
 assert (P:0<=fZ ka) by (rewrite fZ_pow by exact H;apply Z.pow_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (fZ ka) P K) as B.
 rewrite Z.mul_assoc,(Z.mul_comm (fZ ka) 16),<-Z.mul_assoc in B.
 rewrite (Z.mul_assoc (fZ ka) 30), (Z.mul_comm (fZ ka) 30),<-Z.mul_assoc in B.
 rewrite (Z.mul_assoc (fZ ka) 7),(Z.mul_comm (fZ ka) 7),<-Z.mul_assoc in B.
 unfold bA15,pZ. lia.
Qed.
End lin3e361_price.

Module lin3e361_credit.
Import Individual62 lin3e35_kap lin3e36_res lin3e196_born lin3e36_resK lin3e89_arr lin3e89_pop lin3e360_gap lin3e360_head lin3e361_price lin3e93_sweep
 lin3e360_limit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem credit_bound ka nn i a c :
 (3<=ka)%nat -> (i<=i0K ka)%nat -> birth_cost (P0K ka) c ->
 fitsK ka nn -> (a+4<=nn)%nat ->
 4*creditA ka i a c<=p4 (S (PK ka)).
Proof.
 intros H J B F A. pose proof (head_price _ _ _ H F A).
 pose proof (token_cap ka i c H J B).
 replace (S (PK ka)) with (baseE ka) by (unfold PK,baseE;lia).
 unfold creditA,baseE,roomK,gZ,pZ in *. lia.
Qed.
End lin3e361_credit.

Module lin3e361_rear.
Import Individual62 lin3e35_kap lin3e36_res lin3e136_gap lin3e196_born lin3e36_resK lin3e197_turn lin3e209_supply lin3e216_room lin3e213_train
 lin3e226_descent lin3e361_train lin3e361_end lin3e361_merge lin3e360_head lin3e360_gap lin3e360_pair lin3e361_credit lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma long_rear ka i c v b :
 3<=ka -> i<=i0K ka ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 Z.of_nat b=leftE ka i c v -> long_space (PK ka) b.
Proof.
 intros H J V B.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (compare_p4 (S (S (S (sizeE (PK ka))))) (S (next_size (P0K ka)))
   ltac:(unfold sizeE,tailSize,PK,next_size,end_size,tsize;lia)) as M.
 rewrite (base_scale (S (sizeE (PK ka)))),base_scale,fourS in M.
 pose proof (compare_p4 (baseE ka) (sizeE (PK ka)) ltac:(unfold baseE,sizeE,tailSize,PK;lia)).
 pose proof (compare_p4 (S (S (PbK ka))) (baseE ka) ltac:(unfold PbK,baseE;lia)).
 pose proof (p4_Lp (baseE ka-1)) as L. replace (S (baseE ka-1)) with (baseE ka) in L
  by (unfold baseE;lia).
 pose proof (lin3e360_limit.lead_cap ka i H J) as Lc. rewrite fourS in Lc.
 pose proof (four_pos (baseE ka)).
 unfold leftE,offsetE,startCost,exitCost in B. rewrite (fourS (baseE ka)) in B.
 unfold long_space. lia.
Qed.
Lemma both_spaces ka nn i a c b v g :
 3<=ka -> i<=i0K ka -> fitsK ka nn -> a+4<=nn ->
 birth_cost (P0K ka) c -> Z.of_nat g=creditA ka i a c ->
 (25000*p4 (P0K ka)<=Z.of_nat g)%Z ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 Z.of_nat b=leftE ka i c v ->
 short_space (PK ka) g /\ long_space (PK ka) b.
Proof.
 intros H J F A B G L V E. split;[|exact (long_rear _ _ _ _ _ H J V E)].
 pose proof (PZ ka H). pose proof (lZ ka H). pose proof (four_pos (P0K ka)).
 split;[unfold PK;lia|]. split;[lia|]. rewrite G. exact (credit_bound _ _ _ _ _ H J B F A).
Qed.
End lin3e361_rear.

Module lin3e225_return.
Import lin3t_round lin3b1_jump lin3r20_round lin3e190_merge lin3e38_lvk lin3e213_train lin3e215_cut lin3e218_limit lin3e216_room lin3e218_zero lin3e93_sweep.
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
 unfold count0,credit,massO,bias,normal,width0. cbn [baseF tlen tc length]. lia.
Qed.
End lin3e225_return.

Module lin3e365_budget.
Import List Arith NArith ZArith Lia Individual62 ES_v3 lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e82_word lin3e136_gap lin3e38_lvk
 lin3e208_gaps lin3e212_bill lin3e197_turn lin3e197_dash lin3e209_supply lin3e216_room lin3e213_train lin3e356_width lin3e214_end lin3e359_end
 lin3e360_gap lin3e35_cst lin3e359_train lin3e359_cross lin3e359_turn lin3e359_walk lin3e225_return lin3e93_sweep ListNotations.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma early_width ka i : (3<=ka)%nat -> (i<=i0K ka)%nat ->
 Z.of_nat (pair_width ka i)<=5000*p4 (S (P0K ka)).
Proof.
 intros H J. pose proof (PZ ka H). pose proof (lZ ka H).
 set (u:=Z.to_nat (startCost ka)).
 assert (A:Z.of_nat u=startCost ka).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (U:p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka))).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 destruct (lin3e212_bill.metered ka i u H J U) as (c & X & n & _ & C & L & _ & N & Run).
 pose proof (arrival_width _ _ _ _ _ _ Run) as W.
 pose proof (before_train ka i u c H J C U).
 rewrite cl_P in W by (discriminate||reflexivity). cbn [hc kT tlen tc length] in W.
 pose proof (lin3e35_cst.cellsW_le X).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as T. rewrite <-p4_eq in T. lia.
Qed.
Lemma returned_bound p J : (10<=p)%nat -> windowV p J -> returnV p J<=p4 (S (next_size p)).
Proof.
 intros H A. destruct (regular_train p J H A) as (_ & B & F).
 exact (proj2 (proj2 (regular_end _ _ H B F))).
Qed.
Lemma initial_budget p u w z :
 (10<=p)%nat -> Z.of_nat u<=60*p4 (S p) ->
 Z.of_nat w<=5000*p4 (S p) -> Z.of_nat z<=3*p4 (S (wide p)) ->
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
Definition start4_at m Fb R v h :=
 let p:=P0K (S m+2) in
 lin3w_wipe.CHr (from_index m Fb 4) [2;v] [Tp] (trainE (next_size p) h R).
End lin3e365_start.

Module lin3e365_anchor.
Import Individual62 lin3r_rules lin3e35_kap lin3e36_res lin3e137_cnt lin3e196_born lin3e36_resK lin3e361_train lin3e361_end lin3e361_merge
 lin3e361_zero lin3e213_contact lin3e361_join lin3e360_open lin3e359_end lin3e360_pair lin3e360_head lin3e360_gap lin3e365_start lin3e360_next
 lin3e360_limit lin3e360_drop lin3e361_rear lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition anchored ka a v c b g :=
 let q:=PK ka in
 birth_cost (P0K ka) c /\ c<=4 /\
 Z.of_nat b=leftE ka 4 c v /\ Z.of_nat g=creditA ka 4 a c /\
 short_space q g /\ long_space q b /\
 Z.of_nat (zerosE q g b)=(Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g)%Z /\
 (12*p4 (sizeE q)<=Z.of_nat (remainE q g b))%Z.
Theorem anchor_eight m Fb R nn a v h :
 let ka:=S m+2 in
 4<=i0K ka -> fitsK ka nn -> a+4<=nn -> i0K ka+a=6 ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 exists c b g, anchored ka a v c b g /\
 start4_at m Fb R v h -[tm]->+ stack8 m Fb R a g b h.
Proof.
 intros ka J F A I V. assert (H:3<=ka) by (unfold ka;lia).
 destruct (early_descent ka 4 v H J (Z.le_trans _ _ _ (funds_next ka H) V))
   as (c & y & b & B & C & (Y & _) & (E & _) & T).
 pose proof (sent_big ka 4 c H J B) as L. rewrite <-Y in L.
 destruct (next_base ka nn a y H F ltac:(lia) L) as ((U & _) & Next).
 rewrite Y in U. rewrite I in Next.
 destruct (one_paid ka nn 4 a c y H J (eq_sym I) F ltac:(lia) B C Y U)
   as (g & G & (Lo & _) & _ & Fresh).
 destruct (both_spaces ka nn 4 a c b v g H J F A B G Lo V E) as (P & Q).
 destruct (short_zero _ _ _ P Q) as (Bound & Step).
 exists c,b,g. split.
 - exact (conj B (conj C (conj E (conj G (conj P (conj Q Bound)))))).
 - unfold start4_at. fold ka. rewrite take_pair by
     (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
   eapply progress_trans;[exact (T _ _)|].
   rewrite take_pair by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
   eapply progress_trans;[exact (Next _ _)|].
   eapply evstep_progress_trans;[exact (Fresh _ _)|].
   unfold freshAt,stack8. fold ka.
   replace (baseE ka) with (S (PK ka)) by (unfold baseE,PK;lia). exact (Step _ _ _).
Qed.
End lin3e365_anchor.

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
 lin3e216_room lin3e218_return lin3e92_crossz lin3e83_law lin3e37_lean lin3e92_inv lin3e220_merge lin3e38_l1c lin3e221_partial lin3e221_loop
 lin3e38_sz lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma upper_scales n :
 let ka:=level n in let z:=depth n in
 (PK ka+3<=z /\ S (countT ka)<=z /\ height ka<=z /\ sizeV (t0 n)<=z)%nat.
Proof. unfold level,depth,height,sizeM,PEof. lia. Qed.
Lemma small_rem ka i :
 (3<=ka)%nat -> valOK ka i 2 -> capK ka<=tokJ ka i 2 ->
 remT ka i 2<=8*p4 (PK ka).
Proof.
 intros K V C. destruct (remT_range ka K i 2 ltac:(lia)
   ltac:(unfold expOK,valOK in *;lia) C) as (_ & L & _).
 pose proof (regP ka K) as R. rewrite (AP_R _ R) in L.
 pose proof (L_A _ R). rewrite p4_eq. lia.
Qed.
Lemma small_start n a v rho k :
 let ka:=level n in EntryOKb ka a=true -> shortfall ka a v rho k ->
 Z.of_nat (massStart ka a v)<=64*p4 (depth n).
Proof.
 intros ka G (_ & _ & _ & Y & _).
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (tests ka a K G) as (_ & V & C & _).
 pose proof (small_rem _ _ K V C) as R.
 pose proof (OGPE_K ka K) as E.
 pose proof (regP ka K) as P.
 pose proof (L_A _ P) as L. pose proof (n_A _ P) as W.
 destruct (upper_scales n) as (D & T & _). fold ka in D,T.
 pose proof (compare_p4 _ (depth n) (Nat.le_trans _ _ _ (Nat.le_add_r _ _) D)) as A.
 pose proof (compare_p4 _ _ T) as B.
 rewrite <- p4_eq in W,L. unfold countT in B.
 unfold massStart,gainM,lin3e212_edge.margin,lin3e212_merge.debit.
 unfold family. set (x:=remT ka (i6K ka a) 2) in *.
 replace ((AvK ka+1)*x) with (AvK ka*x+x) by (rewrite Z.mul_add_distr_r,Z.mul_1_l;reflexivity).
 clear - E Y B A R W L. lia.
Qed.
End lin3e225_start.

Module lin3e225_gap.
Import lin3e35_cst lin3b1_jump lin3e35_kap lin3e20_zone lin3e213_pair lin3e203_parent lin3e201_apply lin3e216_room lin3e218_pair lin3e218_return lin3e104_cst
 lin3e92_inv lin3e212_cost lin3e220_merge lin3e220_branches lin3e220_choice lin3e38_l1c lin3e222_child lin3e221_partial lin3e221_loop lin3e38_sz
 lin3e223_place lin3e223_return lin3e225_start lin3e225_return lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem early_limit n nn a v g h rho k :
 ready_pair n nn a v g h -> lin3e212_short.shortfall (level n) a v rho k -> 0<=outputV n a v g ->
 Z.of_nat (returnCount n a v g)<=110*p4 (depth n).
Proof.
 intros (_ & _ & G & _ & (_ & Y) & _) A O. set (ka:=level n).
 pose proof (small_start n a v rho k G A) as R.
 destruct (upper_scales n) as (D & T & L & W).
 assert (Z0:(5<=depth n)%nat) by (unfold depth,sizeV;lia).
 pose proof (compare_p4 _ _ L) as U.
 exact (return_limit (depth n) (massStart ka a v) (countT ka) (sizeV (t0 n)) g
    (outputV n a v g) Z0 (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) T) W R (Z.le_trans _ _ _ Y U) O).
Qed.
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
 pose proof (L1C_K ka K) as (C & _).
 unfold upperRemainder,gapUpper,upperCost,afterChild,upperP in *. lia.
Qed.
End lin3e225_gap.

Module lin3e206_toll.
Import Individual62 lin3e35_kap lin3e17_any lin3e93_sweep lin3e197_turn lin3e197_bounds lin3e197_dash lin3e197_span lin3e91_chain.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition credit m :=
 let p := P0K (S (S m)+2) in
 thrD m + 3*p4 (S (wide p)).
Lemma toll_ceiling p G : permit p G -> toll p G <= 3*p4 (S (wide p)).
Proof.
 intro T. destruct (child_path p G T) as (X & n & (L & E & _) & _).
 pose proof (Ew_ub X) as A. rewrite E,L,<-p4_eq in A.
 pose proof (first_scale (wide p) ltac:(unfold wide;lia)) as B.
 unfold gap1 in B. unfold toll. lia.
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
   The parity split belongs to this one physical transition. *)
Theorem paid_death m a tail d :
 (exists X,lin3e25_body.Fin X /\ tail=mk6 *> X) ->
 0<=d -> credit m+d<=Z.of_N a ->
 exists gd,lin3d38_level0.Barr0
   (lin3e23_body.retS (List.map N.to_nat (lin3e84_seq.pinchK m)) ([S0]^^(N.to_nat a) *> tail)) -[tm]->+
   DthAt (S m) (Fb1R (S m)) false gd tail /\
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
 destruct (Nat.even m) eqn:H.
 - destruct (pinch_death_e m a 0 X J F H) as (gd & E & R).
   pose proof (eq_trans E (regular_gap m _ J)) as G.
   exists gd. split;[rewrite DthAt_Er by exact (evS_f m H);exact R|exact (conj G (Room gd G))].
 - destruct (pinch_death_o m a 0 X J F ltac:(unfold Nat.odd;rewrite H;reflexivity)) as (gd & E & R).
   pose proof (eq_trans E (regular_gap m _ J)) as G.
   exists gd. split;[rewrite DthAt_Or by exact (evS_t m H);exact R|exact (conj G (Room gd G))].
Qed.

Theorem enter_regular m P s c d :
 0<=d -> swForm (SwO P s c) -> credit m+d<=Z.of_N (aO s c) ->
 exists gd, swCfg m (SwO P s c) -[tm]->+
   DthAt (S m) (Fb1R (S m)) false gd (farS (FarO P)) /\
   Z.of_nat gd=minGap m+(Z.of_N (aO s c)-thrD m) /\ room_after m gd d.
Proof.
 intros D (A & B & C) Rich.
 destruct (paid_death m (aO s c) _ d (Fin_farS (FarO P) A) D Rich) as (gd & Go & G).
 exists gd. split;[exact (progress_trans _ _ _ _ (sweepO_pinch m P s c A B C) Go)|exact G].
Qed.
Lemma nonnegative_scale k : 0<=3*p4 k.
Proof. pose proof (four_pos k). lia. Qed.
End lin3e358_entry.

Module lin3e394_cross.
Import Individual62 lin3r_rules lin3d25_train lin3e107_cfold lin3e51_wake lin3e50_btrain lin3e82_tok lin3e51_sweepv lin3e213_train lin3e233_mark
 lin3e233_middle lin3e233_word lin3e366_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition before_drop q p I j l h r dst :=
 let z:=sizeD q p in let V:=valueD p I in
 exists W n g, Rep (KV,[0],z,(V-Z.of_nat h)%Z) W (N.of_nat g) /\
 dst=cfgK KV [0] W l n ([S0]^^g *> r) /\
 h-chargeD q p<=g /\
 (Z.of_nat (chargeD q p)+12*Z.of_nat z<=V<=p4 (S z))%Z /\
 (Z.of_nat n+Z.of_nat (cl KV [0%nat] W)+Z.of_nat g=
  Z.of_nat (j+trainMass (S (S p))+14)+Z.of_nat h)%Z.
Theorem cross_only q p I X N h :
 scales3 q p -> lin3e233_middle.middle q I -> Rep (firstOdd q I) X N ->
 chargeD q p<=h ->
 forall l j r, exists dst,
 cfgS (firstOdd q I) X l j ([S0]^^(N.to_nat N) *>
    trainR (dts (S (S p))) (Db *> [S0]^^h *> r)) -[tm]->* dst /\
 before_drop q p I (j+cl K1 [0] X+N.to_nat N) l h r dst.
Proof.
 intros H M R U l j r. destruct (crossD _ _ _ H M) as ((L & A & C) & Step).
 set (b:=chargeD q p) in *. set (z:=sizeD q p) in *. set (V:=valueD p I) in *.
 destruct (lin3f79_base.vobjXC_ok _ _ _ Step X N R l j ([S0]^^(h-b) *> r))
    as (W & G & n & P & Run & Len).
 cbn [objsV] in Run. rewrite !Nat2N.id,dts_dtsN in Run.
 cbn [olen1 clS firstOdd] in Len. rewrite Nat2N.id in Len.
 assert (D:Rep (KV,[0],z,(V-Z.of_nat h)%Z) W (N.of_nat (N.to_nat G+(h-b)))).
 { destruct P as (E & F & T & B). split;[exact E|]. split;[exact F|]. split;[exact T|]. lia. }
 eexists. split.
 - replace h with (b+(h-b)) at 1 by lia. rewrite zsplit. exact Run.
 - exists W,n,(N.to_nat G+(h-b)). split;[exact D|]. split;[rewrite zsplit;reflexivity|].
   split;[lia|]. split;[exact (conj L A)|]. unfold trainMass. lia.
Qed.
End lin3e394_cross.

Module lin3e366_drop.
Import Individual62 lin3r_rules lin3r_round lin3k_phi lin3d25_train lin3w_wipe lin3e107_cfold lin3e136_gap lin3e51_wake lin3e50_btrain lin3e136_dv
 lin3e203_ret lin3e216_room lin3e213_train lin3e233_mark lin3e233_train lin3e233_middle lin3e233_word lin3e366_train lin3e394_cross lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition billD q V := (V+p4 (S q)+8*Z.of_nat (Lp (q-1))+8)%Z.
Definition nextD q V h := Z.to_nat (Z.of_nat h-billD q V).
Definition returnD q p I B :=
 (Z.of_nat (B+trainMass (S (S p))+14)+valueD p I+
  p4 (S (sizeD q p))-4*Z.of_nat (sizeD q p)+1)%Z.
Theorem train_return q p I X N h : scales3 q p -> lin3e233_middle.middle q I ->
 Rep (firstOdd q I) X N ->
 let z:=sizeD q p in let V:=valueD p I in
 (2*power z<=Z.of_nat h)%Z ->
 (0<=billD z V<=power z /\ Z.of_nat (nextD z V h)=Z.of_nat h-billD z V)%Z /\
 forall l j r, exists y,
 (p4 (S z)<=Z.of_nat y /\ Z.of_nat y=returnD q p I (j+cl K1 [0] X+N.to_nat N)%nat)%Z /\
 cfgS (firstOdd q I) X l j ([S0]^^(N.to_nat N) *>
    trainR (dts (S (S p))) (Db *> [S0]^^h *> r)) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (end_train z (nextD z V h) r).
Proof.
 intros H M R z V U. destruct (crossD _ _ _ H M) as ((L & A & C) & _).
 set (b:=chargeD q p) in *. fold z V in L,A,C.
 assert (Z0:10<=z) by (unfold z,sizeD,z3;destruct H;lia).
 assert (Cost:(0<=billD z V<=power z)%Z).
 { pose proof (p4_Lp (z-1)) as T. replace (S (z-1)) with z in T by lia.
   unfold billD,power. rewrite <-p4_eq. replace (z+3) with (S (S (S z))) by lia.
   rewrite !fourS. rewrite fourS in A. lia. }
 split;[unfold nextD;lia|]. intros l j r.
 destruct (cross_only q p I X N h H M R ltac:(lia) l j r)
   as (dst & Run & W & n & g & D & Eq & Room & _ & Len).
 fold b in Room. fold z V in D.
 assert (D0:(p4 (S z)<=power z)%Z) by
   (unfold power;rewrite <-p4_eq;apply compare_p4;lia).
 destruct (death_V 0 z _ W _ ltac:(lia) D ltac:(lia) ltac:(lia)
   ltac:(unfold gdead,billD in *;lia) l n r) as (y & Path & Y).
 exists y. split.
 - unfold returnD. fold z V. lia.
 - rewrite Eq in Run. rewrite Nat2N.id in Path. unfold end_train,nextD,billD. unfold gdead in Path.
   replace (Z.of_nat h-(V+p4 (S z)+8*Z.of_nat (Lp (z-1))+8))%Z with
   (-(V-Z.of_nat h)-p4 (S z)-8*Z.of_nat (Lp (z-1))-8)%Z by ring.
   exact (evstep_trans _ _ _ _ Run Path).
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
Import lin3r_rules lin3e20_zone lin3e212_merge lin3e216_room lin3e214_ceiling lin3e104_cst lin3e212_cost lin3e220_boundary lin3e223_place
 lin3e224_cross lin3e224_merge lin3e38_fin lin3e225_short lin3e225_contact lin3e213_train lin3e213_contact lin3e498_band lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma short_band ka z d y :
 let q:=qHigh ka in
 (3<=ka)%nat -> (z+5<=q)%nat -> highBand ka d -> (4<=y)%nat -> Z.of_nat y<=120*p4 z ->
 let D:=upperDebt ka d y in
 p4 q<=2*D /\ 2*D<3*p4 q.
Proof.
 intros q K F (L & B & _) Y U D.
 assert (S1:SzOK (upperP ka)) by exact (szPL ka 1 K).
 assert (P:0<=d) by (unfold lo2K in L;lia).
 pose proof (merge_floor _ S1 d P) as A.
 pose proof (ceiling _ S1 d ltac:(unfold upperP,Pnx;lia)
   ltac:(unfold D02K in B;lia)) as C.
 replace (z+5)%nat with (S (S (S (S (S z))))) in F by lia.
 pose proof (compare_p4 _ _ F) as T. rewrite !fourS in T.
 pose proof (four_pos z).
 unfold D,upperDebt,lin3e212_merge.debit,q. unfold q in T.
 rewrite high_eq in T |- *. rewrite !p4_eq in T,U,H |- *. clear - T U H A C Y. rewrite p4_eq in T. lia.
Qed.
Local Open Scope nat_scope.
Theorem contact_band ka z d y rho m l Xs X r :
 let q:=qHigh ka in
 let D:=upperDebt ka d y in let B:=upperMass ka d y in
 3<=ka -> z+5<=q -> highBand ka d -> highPaid ka d rho m ->
 4<=y -> (Z.of_nat y<=120*p4 z)%Z ->
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 ready q D B /\
 highState ka l Xs X y r rho m -[tm]->* highContact ka d y l Xs X r.
Proof.
 intros q D B K Scale A H Y L.
 pose proof (short_band ka z d y K Scale A Y L) as R. fold q D in R.
 destruct (high_values _ _ _ _ _ H Y) as (J & E & M).
 fold q D B in J,E,M.
 pose proof (signed_contact q rho (N.to_nat m) (y-4) 0 (highLeft l Xs X) r J) as P.
 cbv zeta in P. rewrite E,M in P.
 destruct P as (Run & V).
 destruct (select_contact _ _ _ _ _ _ _ V) as (_ & _ & _ & U).
 pose proof (four_pos q).
 split;[exact R|]. split;[apply U;clear - R H0;lia|exact Run].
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

Module lin3e231_mass.
Import lin3e17_val lin3e51_wake lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e213_train lin3d31_death lin3d0_closure lin3e107_cons
 lin3e107_cfold lin3d14_kappa lin3e82_word lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma absorb_cost q p W m X k :
 length W=S q ->
 (forall l r,
 cfgR l m (enc (2::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> r)) -[tm]->*
 cfgR l k (lin3e82_word.regP [0] X) (tc t1 *> r)) ->
 k + cl K1 [0] X <= m + 9*S q + 19 + 6*Lp p + trainMass p.
Proof.
 intros L H.
 pose proof (conserve_R m (enc (2::dg W)) ([S0]^^(6*Lp p)++trainL (dts p)++DdE)
   k (lin3e82_word.regP [0] X) (tc t1)) as A.
 specialize (A ltac:(intros l r;rewrite !Str_app_assoc,<-trainR_L;exact (H l r))).
 rewrite !length_app,lpow_length,<-dts_dtsN,trainL_len,rl_enc in A.
 change (length DdE) with 14 in A.
 cbn [length dsum] in A. rewrite dg_len',L in A.
 pose proof (dsum_dg_le W) as D. rewrite L in D.
 change (k+(rl (lin3e82_word.regP [0] X)+length (tc t1))<=m+9*S q+19+6*Lp p+tlenN (dtsN p)).
 lia.
Qed.
End lin3e231_mass.

Module lin3e231_size.
Import lin3e51_wake lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e17_any lin3e190_merge lin3e38_lvk lin3e213_train lin3e216_room lin3e38_sz
 lin3e225_born lin3d31_death lin3d0_closure lin3e226_train lin3e226_descent lin3e82_word lin3e231_mass lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma counter_stop q d B p A t c : collisionData q d B p A t c -> Z.of_nat t<=Z.of_nat B.
Proof.
 intros (W & h & b & L & (_ & _ & _ & _ & V & _) & _). unfold full in V. lia.
Qed.
Lemma token_bound q p W m X k :
 (10<=p<=q)%nat -> length W=S q -> length X=trainExit q p ->
 Z.of_nat m<=256*p4 q+3 ->
 (forall l r,
 cfgR l m (enc (2%nat::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> r)) -[tm]->*
 cfgR l k (lin3e82_word.regP [0%nat] X) (tc t1 *> r)) ->
 exitToken (trainExit q p) (Ew X) X k<=16*p4 (trainExit q p).
Proof.
 intros J L T M A.
 pose proof (absorb_cost _ _ _ _ _ _ L A) as H.
 pose proof (Ew_ub X) as U. rewrite T,<-p4_eq,fourS in U.
 pose proof (mass_formula p) as G. pose proof (lin3e17_law.LpN_Z p) as B.
 rewrite LpN_eq,<-p4_eq,fourS in B.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (compare_p4 p q ltac:(lia)).
 pose proof (compare_p4 (S (S (S (S q)))) (trainExit q p) ltac:(unfold trainExit;lia)) as C.
 rewrite !fourS in C. unfold exitToken. rewrite fourS. lia.
Qed.
End lin3e231_size.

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
 intros K (_ & B & _) Y.
 pose proof (regP2 ka K) as R. fold (upperP ka) in R.
 pose proof (EzR _ R) as A.
 rewrite (KR_R _ R),(UoN_R _ R),(KdC_R _ R) in A.
 pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (lvg2_K ka K) as H.
 destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & D & _).
 pose proof (compare_p4 (upperP ka) (qHigh ka) ltac:(unfold qHigh;lia)) as Q. rewrite !p4_eq in Q.
 unfold upperMass. cbv zeta. rewrite (KR_R _ R). rewrite p4_eq in Y |- *.
 lia.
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
Lemma jump_formula ka :
 5*jumpSize ka (throughD ka (depthD ka))=61*next_size (P0K ka)+105.
Proof.
 unfold jumpSize,third,throughD,endHeight,qHigh,depthD,sizeD,z3,above,childWidth,
   spanD,next_size,end_size,tsize,upperP,Pnx,PK. lia.
Qed.
End lin3e373_cost.

Module lin3e536_limit.
Import lin3e38_lvk lin3e213_train lin3e216_room lin3e233_mark lin3e233_train lin3e366_train lin3e366_drop lin3e203_ret lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4 valueD.
Theorem token_ceiling q p I B :
 let z:=sizeD q p in
 scales3 q p -> Z.of_nat B<=8*p4 q ->
 billD z (valueD p I)<=power z ->
 returnD q p I B<=80*p4 z.
Proof.
 intros z L H D.
 assert (A:(5<=S (S p) /\ S (S p)<=z /\ q<=z)%nat)
   by (unfold z,sizeD,z3;destruct L;lia).
 pose proof (mass_formula (S (S p))) as F.
 pose proof (p4_lin (S (S p)) ltac:(lia)) as M. rewrite <-p4_eq in M.
 pose proof (compare_p4 (S (S p)) z ltac:(lia)).
 pose proof (compare_p4 q z ltac:(lia)).
 pose proof (four_pos z).
 unfold returnD. fold z. unfold billD,power in D.
 rewrite <-p4_eq in D. replace (z+3)%nat with (S (S (S z))) in D by lia.
 rewrite (fourS (S (S z))),(fourS (S z)),fourS in D. rewrite fourS,!Nat2Z.inj_add. lia.
Qed.
End lin3e536_limit.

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
 pose proof (valOKh_valOK ka K _ _ H) as J.
 pose proof (lin3e92_inv.Yq_pos ka K i (2+t) ltac:(lia)
  (valOKh_exp ka K _ _ (V i t ltac:(lia)))) as P.
 change (0<amount ka i t) in P.
 unfold gates. rewrite !merge_amount by (try exact K;apply V;lia).
 unfold enables. rewrite (cross_Y ka K (i+4) (2+S t) ltac:(lia) (valOKh_exp ka K _ _ H)).
 fold (amount ka (i+4) (S t)). rewrite B,C,D.
 split.
 - intros (_ & _ & _ & L). lia.
 - intro L. split;[lia|]. split;[lia|]. split;[split;[exact J|lia]|lia].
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
Import lin3b1_jump lin3e16_child lin3e56_memo lin3e72_run lin3e72_ind lin3e84_seq lin3e76_stop lin3e106_ev lin3e106_link lin3e72_join lin3e196_num
 lin3e65_const lin3e22_chk lin3e35_kap lin3e123_chk.
Local Open Scope Z_scope.
Lemma upper_tA m : Nat.odd m=true ->
 3*tAS m<=5*scale m^2.
Proof.
  intro Ho. set (b:=0%N). assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  pose proof (tA_even (S m) (seqL m) Hm He HR _ HF) as ET.
  destruct (factsE (S m) (seqL m) Hm He HN HL) as (P & A & L & L1 & Z0 & Z1 & V & V1 & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ, ET.
  replace (Z.of_nat (2 * lp (seqL m) + 4)) with (2 * Z.of_nat (lp (seqL m)) + 4) in ET by lia.
  rewrite (tAS_oddm m E).
  assert (0<scale m) by (unfold scale,lin3e16_child.FF;apply Z.pow_pos_nonneg;lia).
  lia.
Qed.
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
 lin3e472_cost lin3e742_even.
Local Open Scope Z_scope.
Lemma both_tA m : 3*tAS m<=5*scale m^2.
Proof.
 destruct (Nat.even m) eqn:E;[exact (upper_even m E)|].
 apply upper_tA. unfold Nat.odd. now rewrite E.
Qed.
Lemma all_credit m : credit m<=ceiling m.
Proof.
 pose proof (both_tA m) as A.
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
Import Individual62 lin3e35_kap lin3e36_res lin3e208_value lin3e209_supply lin3e216_room lin3e213_train lin3e226_descent lin3e214_end lin3e20_zone
 lin3e359_end lin3e360_pair lin3e360_head lin3e360_gap lin3e213_pair lin3e38_l1c lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma left_ceiling ka i c v :
 (3<=ka)%nat -> (i<=i0K ka)%nat -> (c<=4)%nat ->
 leftE ka i c v<=Z.of_nat v.
Proof.
 intros H J C. pose proof (offset_upper ka i c H J C).
 pose proof (high_value ka i H J) as A. rewrite fourS in A.
 pose proof (four_pos (P0K ka)). pose proof (four_pos (S (baseE ka))).
 unfold leftE,exitCost. lia.
Qed.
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
 destruct (crossD _ _ _ A M) as ((_ & B & _) & _).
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
Definition post_saved m Fb R y f :=
 let ka:=S m+2 in
 lin3w_wipe.CHr (ls (from_index m Fb 12) (btoks (stripe ka 10 1))) [2;y] [Tp] (end_train (depthD ka) f R).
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
Import Individual62 lin3r_rules lin3e35_kap lin3e36_res lin3e196_born lin3e205_turn lin3e197_span lin3e359_end lin3e360_gap lin3e360_pair
 lin3e361_train lin3e361_merge lin3e361_rear lin3e361_zero lin3e361_end lin3e483_gap lin3e483_back lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition paid_before ka i y b l r src :=
 let p:=PK ka in
 exists j g t, birth_cost (P0K ka) j /\ j<=4 /\
 Z.of_nat g=rebate ka i y j /\ Z.of_nat t=sentE ka (i+2) j /\
 (6000*p4 (P0K ka)<=Z.of_nat g)%Z /\ short_space p g /\ long_space p b /\
 (Z.of_nat (zerosE p g b)=Z.of_nat b+lin3e213_contact.base (sizeE p)-valueE p g /\
  12*p4 (sizeE p)<=Z.of_nat (remainE p g b))%Z /\
 src -[tm]->+ stackE p g b l [2;t] r.
Theorem before_return ka i c y b v l r src :
 3<=ka -> i+3<=i0K ka -> birth_cost (P0K ka) c ->
 Z.of_nat y=sentE ka i c -> (p4 (S (baseE ka))<=Z.of_nat y)%Z ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z -> Z.of_nat b=leftE ka i c v ->
 src -[tm]->+ input ka (i+2) y l (lin3e197_span.behind (baseE ka) b r) ->
 paid_before ka i y b l r src.
Proof.
 intros K J B Y L V G Run.
 destruct (retreat ka i c y K J B Y L)
   as (j & g & t & Bj & C & E & T & F & Sg & Path).
 pose proof (long_rear ka i c v b K ltac:(lia) V G) as Sb.
 destruct (short_zero _ _ _ Sg Sb) as (Zg & End).
 exists j,g,t. split;[exact Bj|]. split;[exact C|]. split;[exact E|]. split;[exact T|].
 split;[exact F|]. split;[exact Sg|]. split;[exact Sb|]. split;[exact Zg|].
 exact (progress_trans _ _ _ _ Run (progress_trans _ _ _ _ (Path l b r) (End l [2;t] r))).
Qed.
End lin3e483_join.

Module lin3e490_anchor.
Import Individual62 lin3r_rules lin3e35_kap lin3e36_res lin3e137_cnt lin3e196_born lin3e354_birth lin3e360_limit lin3e359_return lin3e359_end
 lin3e360_pair lin3e361_train lin3e361_merge lin3e361_zero lin3e483_uniform lin3e83_law lin3e484_tag lin3e480_early lin3e484_both lin3e360_open
 lin3e361_end lin3e485_same lin3e213_contact lin3e365_merge lin3e365_start lin3e365_anchor lin3e483_join lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition saved ka v c b :=
 let q:=PK ka in let g:=gap_at_six ka in
 birth_cost (P0K ka) c /\ c<=4 /\ Z.of_nat b=leftE ka 4 c v /\
 short_space q g /\ long_space q b /\
 (Z.of_nat (zerosE q g b)=Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g /\
  12*p4 (sizeE q)<=Z.of_nat (remainE q g b))%Z.
Definition at_eight m Fb R b h :=
 let ka:=S m+2 in
 stackE (PK ka) (gap_at_six ka) b (from_index m Fb 8)
    [2;Z.to_nat (amount ka 6)] (suffix12 m R h).
Theorem save_early m Fb R v h :
 let ka:=S m+2 in
 10<=ka -> (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 exists c b, saved ka v c b /\ start4_at m Fb R v h -[tm]->+ at_eight m Fb R b h.
Proof.
 intros ka K V. assert (H:3<=ka) by lia.
 assert (J:4+3<=i0K ka) by (unfold i0K;pose proof (Nat.div_mod ka 2 ltac:(lia));
    pose proof (Nat.mod_upper_bound ka 2 ltac:(lia));lia).
 destruct (early_descent ka 4 v H ltac:(lia) (Z.le_trans _ _ _ (funds_next ka H) V))
   as (c & y & b & B & C & (Y & _) & (E & _) & T).
 pose proof (sent_big ka 4 c H ltac:(lia) B) as L. rewrite <-Y in L.
 assert (A:paid_before ka 4 y b (from_index m Fb 8) (suffix12 m R h) (start4_at m Fb R v h)).
 { eapply (before_return ka 4 c y b v _ _ _ H J B Y L V E).
   unfold start4_at. rewrite take_pair by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
   pose proof (T (from_index m Fb 6) (trainE (next_size (P0K ka)) h R)) as Run.
   rewrite take_pair in Run by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
   exact Run. }
 destruct A as (j & g & t & Bj & _ & G & U & _ & F & P & Z & Run).
 assert (Eq:gap_at_six ka=g).
 { pose proof (proj1 (retreat_rem ka 4 _ _ j H J B Y L Bj)) as EqR.
   unfold gap_at_six. change (4+2) with 6 in EqR. rewrite <-EqR,<-G,Nat2Z.id. reflexivity. }
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (I:Z.to_nat (amount ka 6)=t).
 { rewrite (proj1 (pre_amount ka 6 H ltac:(lia))).
   rewrite (birth_round (P0K ka) _ ltac:(lia) Bj) in U.
   change (Z.of_nat t=early_amount ka 6) in U. rewrite <-U,Nat2Z.id. reflexivity. }
 exists c,b. unfold saved,at_eight. cbv zeta. fold ka. rewrite Eq,I.
 exact (conj (conj B (conj C (conj E (conj F (conj P Z))))) Run).
Qed.
Theorem save_both m Fb R v h :
 let ka:=S m+2 in
 4<=ka -> (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 exists c b, saved ka v c b /\ start4_at m Fb R v h -[tm]->+ at_eight m Fb R b h.
Proof.
 intros ka K V. destruct (le_dec 10 ka) as [A|A].
 - exact (save_early _ _ _ _ _ A V).
 - destruct (fits_open ka K) as (J & F).
   destruct (proj2 (align_open ka K) ltac:(lia)) as (a & E).
   destruct (anchor_eight m Fb R 9 a v h J F ltac:(lia) E V)
     as (c & b & g & (B & C & G & Y & P & Q & W) & Path).
   fold ka in B,G,Y,P,Q,W.
   rewrite (regular_gap ka a c K E B) in Y.
   assert (D:gap_at_six ka=g) by (unfold gap_at_six;lia).
   assert (U:amount ka 6=tok1 ka (i0K ka+a)).
   { rewrite <-E. apply (aligned_amount ka a 9 ltac:(lia) F ltac:(lia)). }
   exists c,b. unfold saved,at_eight. cbv zeta. fold ka. rewrite D,U.
   exact (conj (conj B (conj C (conj G (conj P (conj Q W))))) Path).
Qed.
End lin3e490_anchor.

Module lin3e490_max.
Import Individual62 lin3e35_kap lin3e36_res lin3e17_law lin3e38_lvk lin3e213_train lin3e361_merge lin3e361_zero lin3e361_end lin3e485_same
 lin3e222_guard lin3e213_contact lin3e222_child lin3e365_bound lin3e38_l1c lin3e490_anchor lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma saved_ceiling ka v c b : (3<=ka)%nat -> (4<=i0K ka)%nat ->
 saved ka v c b -> let g:=gap_at_six ka in
 Z.of_nat (afterChild ka (remainE (PK ka) g b))<=Z.of_nat v.
Proof.
 intros H J (_ & C & E & P & Q & Z & L) g. fold g in P,Z,L.
 pose proof (left_ceiling ka 4 c v H J C).
 pose proof (exit_scale _ _ P) as ((M & U) & _).
 pose proof (base_range (sizeE (PK ka))).
 pose proof (four_pos (S (PK ka))).
 pose proof (ccU_K ka H) as D.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as A. rewrite <-p4_eq in A.
 pose proof (lin3e38_lvk.p4_lin (S (childWidth ka)) ltac:(unfold childWidth,PK;lia)) as F.
 rewrite <-p4_eq in F. unfold childWidth in A,F. unfold afterChild,remainE. lia.
Qed.
End lin3e490_max.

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
 lin3e356_parent lin3e35_kap lin3e36_res lin3e78_old lin3e96_ind.
Local Open Scope nat_scope.
Theorem initial_parent m Fb gd R d lim src :
 let ka:=S m+2 in let p:=P0K ka in
 (0<=d)%Z -> (forall c, c<=4 -> (lin3e197_span.toll p (left_gap ka 0 c)+d<=Z.of_nat gd)%Z) ->
 (Z.of_nat gd<=fst lim /\ Z.of_nat gd mod 4=snd lim)%Z ->
 src = DthAt m Fb false gd R ->
 regular_window_tag m Fb R d lim src.
Proof.
 intros ka p D Room Top Start.
 destruct (exit_base m false) as (X & n & h & b & K & c & x & Z & j & O & Run).
 pose proof O as ((_ & Birth & C & _ & F) & Drop & Spec).
 assert (A:3<=ka) by (unfold ka;lia).
 pose proof (enabled ka 0 c A ltac:(lia) C) as P.
 set (l:=resN (Lres m Fb) (List.map (lin3e78_old.chk ka) (seq 2 (cntA m false-2)))).
 specialize (Room c C).
 destruct (parent_return p (left_gap ka 0 c) Z j gd x _ (3+n) l R P Spec Drop F
  ltac:(clear - D Room;lia)) as (y & Y & Path).
 pose proof (wide_floor _ _ P) as U. fold p in U.
 assert (Far:far_enough ka y).
 { pose proof (PZ ka A). pose proof (lZ ka A). apply far_large with (wide p).
   - unfold p,wide,PbK. lia.
   - unfold top_exit in Y. clear - U Y. unfold wide in *. lia. }
 set (g:=Z.to_nat (Z.of_nat gd-lin3e197_span.toll p (left_gap ka 0 c))).
 destruct (parent_sum ka 0 X n h b K c x Z j y A ltac:(lia) O Far l (lin3e197_span.behind (wide p) g R))
   as (u & B & Lo & Mod & Back).
 exists c,x,y,u,g. split;[exact Birth|]. split;[exact C|]. split;[exact Drop|].
 split;[exact Y|]. split;[exact (conj Lo B)|]. split;[exact Mod|].
 pose proof (toll_floor _ _ P) as Toll. fold p in Toll.
 pose proof (toll_mod p (left_gap ka 0 c)) as Zero.
 split;[unfold tagged,g;clear - D Room Toll Top Zero;lia|].
 rewrite Start.
 eapply progress_trans;[exact (Run Fb gd R)|].
 eapply progress_evstep_trans;[|exact Back].
 unfold leave. cbv zeta. rewrite app_assoc. exact Path.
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
