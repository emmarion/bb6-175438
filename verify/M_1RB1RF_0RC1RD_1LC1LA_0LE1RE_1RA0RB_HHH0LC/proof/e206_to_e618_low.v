(* 29 former files, each a module of its old name. *)
From L3 Require lin3e224_bounds lin3d38_level0 lin3e27_geo lin3b1_jump lin3e105_skel lin3e134_tok lin3e16_child lin3e212_merge lin3e35_kap
 lin3e82_word lin3e93_sweep lin3e94_reg lin3e9_inv lin3k_phi lin3r_round lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e107_to_e472_return e12_to_e12_place e111_conv_to_int b2_to_s3_walk c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand
 d25_to_s5_absorb d27_to_d36_late e101_to_i18_meter e112_to_e216_room e115_to_e211_gate e121_to_e202_path e126_to_e402_gate e134_to_i06_rear
 e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e210_to_e690_price e21_to_e196_balance e221_to_e308_gate
 e225_to_e226_exit e22_to_e57_ev e25_to_e67_next e33_to_e509_amount e35_to_e702_origin e360_to_e496_extra e37_to_e127_toti e38_to_e239_charge
 e38_to_e38_fin e56_to_e84_odd e63_to_e72_lev e74_to_e76_ev e74_to_e96_ind e83_to_e105_model e89_to_e493_accept e89_to_e701_range
 e93_to_e191_boundary r2_to_r6_sym r_to_t_count e478_to_e478_gen.
From L3 Require lin3e123_chk lin3e233_train.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e292_room.
Local Open Scope Z_scope.
Definition separation (q p:nat) := (20<=p /\ p+6<=q /\ q+4<=3*p)%nat.
End lin3e292_room.

Module lin3e498_band.
Import lin3e26_step lin3e35_kap lin3e20_zone lin3e89_tokj lin3e83_law lin3e94_reg lin3e92_inv lin3e38_l1c lin3e35_hcr lin3e38_sz lin3e223_place
 lin3e38_k2 lin3e224_balance lin3e27_geo lin3e38_fin lin3e224_class lin3e224_bounds lin3e224_margin lin3e224_guard lin3e480_prices lin3e134_tok.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque Z.of_nat N.of_nat lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e223_place.upperP.
Theorem early_tiny ka i t :
 (3<=ka)%nat -> expOK i (2+t) -> (i+20<=12*ka)%nat ->
 let v:=vv (crK ka) (remT ka i (2+t)) in
 1<=v /\ 100000000000000000000*v<=4^Z.of_nat (PK ka).
Proof.
 intros H E M v. assert (K:(3<=ka)%nat) by lia.
 pose proof (Yq_pos ka K i (2+t) E) as Z0.
 pose proof (Bq_pos ka) as B.
 split.
 - unfold v. rewrite (vv_tok ka K i (2+t) E).
   pose proof (Z.mul_pos_pos (17*Yq ka i (2+t)) (5*Bq ka-1) ltac:(lia) ltac:(lia)). lia.
 - assert (F:expOK (i+20) (2+t)) by (unfold expOK in *;lia).
   pose proof (proj1 (linear_price ka (i+20) (2+t) H ltac:(lia) M F)) as C.
   destruct (remT_range ka K (i+20) (2+t) F C) as (_ & T).
   pose proof (regP ka K) as R. rewrite (AP_R _ R) in T.
   pose proof (L_A _ R) as L.
   pose proof (far_index ka i (2+t) 10 K E) as D.
   change (2*10)%nat with 20%nat in D. fold v in D.
   pose proof (far_index ka i (2+t) 9 K E) as D9.
   change (2*9)%nat with 18%nat in D9. fold v in D9.
   pose proof (remT_f ka K (i+18) (2+t) ltac:(unfold expOK in *;lia)) as G.
   replace (i+18+2)%nat with (i+20)%nat in G by lia.
   pose proof (proj1 (linear_price ka i (2+t) H ltac:(lia) ltac:(lia) E)) as A. destruct (remT_range ka K i (2+t) E A) as (J & _).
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
 (3<=ka)%nat -> expOK i (2+t) -> (i+20<=12*ka)%nat ->
 highBand ka (balanced ka (remT ka i (2+t))).
Proof.
 intros H E M. assert (K:(3<=ka)%nat) by lia.
 destruct (early_tiny ka i t H E M) as (V & Y).
 pose proof (proj1 (linear_price ka i (2+t) H ltac:(lia) ltac:(lia) E)) as A.
 destruct (remT_range ka K i (2+t) ltac:(unfold valOKh,expOK in *;lia) A) as (X & _).
 pose proof (hcr0_K ka K) as C.
 pose proof (regP ka K) as R. pose proof (lin3e38_sz.A_big _ R) as L.
 pose proof (n_A _ R) as D.
 pose proof (slope_bound _ L) as S0'. rewrite <- (FF_A ka K) in S0'.
 fold (upperSlope ka) in S0'.
 pose proof (balance_bound _ (Z.of_nat (PK ka)) (remT ka i (2+t)) (crK ka) (upperSlope ka) L ltac:(lia)
    ltac:(lia) C V Y S0') as B.
 assert (P:0<=vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t)))).
 { rewrite factor_balance. apply Z.mul_nonneg_nonneg;[|lia].
   unfold magnify. assert (0<=upperSlope ka) by (clear - L S0';nia). lia. }
 split;[|split;[|exact P]];clear P;
 unfold balanced,upperBalance,upperBase;rewrite step_delta,(lin3e38_k2.CON_K ka K);
 unfold lo2K,D02K;try rewrite raised_power;unfold Pnx;clear - B;lia.
Qed.
End lin3e498_band.

Module lin3e366_train.
Import lin3e233_train lin3e51_wake.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition sizeD q p := 3+z3 q p.
End lin3e366_train.

Module lin3e361_rear.
Import lin3e35_kap lin3e209_supply lin3e216_room lin3e213_pair lin3e20_zone lin3e360_gap lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma long_rear ka v b :
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 (Z.of_nat v<=Z.of_nat b+16*p4 (baseE ka))%Z ->
 (2*p4 (S (S (sizeM ka)))<=Z.of_nat b)%Z.
Proof.
 intros V B.
 pose proof (compare_p4 (S (S (S (sizeM ka)))) (S (next_size (P0K ka)))
   ltac:(unfold sizeM,PEof,PK,next_size,end_size,tsize;lia)) as M.
 pose proof (compare_p4 (baseE ka) (sizeM ka) ltac:(unfold baseE,sizeM,PEof,PK;lia)).
 rewrite !fourS in M. rewrite fourS in V. rewrite !fourS. lia.
Qed.
End lin3e361_rear.

Module lin3e225_return.
Import lin3e213_train lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma train_limit t z : (t<=z)%nat -> (5<=z)%nat ->
 Z.of_nat (trainMass t)<=4*p4 z.
Proof.
 intros T Z0. pose proof (mass_formula t) as M.
 pose proof (lin3e38_lvk.p4_lin _ Z0) as A. rewrite <-p4_eq in A.
 pose proof (compare_p4 _ _ T). lia.
Qed.
Lemma return_limit z b p q g : (5<=z)%nat -> (p<=z)%nat -> (q<=z)%nat ->
 Z.of_nat b<=64*p4 z -> Z.of_nat g<=p4 z ->
 Z.of_nat (massO p b g+trainMass q)<=77*p4 z.
Proof.
 intros T P Q B G.
 pose proof (train_limit _ _ P T). pose proof (train_limit _ _ Q T).
 pose proof (compare_p4 _ _ T) as F. change (p4 5) with 1024 in F.
 unfold massO. lia.
Qed.
End lin3e225_return.

Module lin3e365_start.
Import lin3r_round lin3e35_kap lin3e359_end lin3d25_train lin3d28_dd lin3e451_pairs lin3e96_ind.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition start4_at m R v h :=
 let p:=P0K (S m+2) in
 lin3t_round.CHr (leftFrom (S m+2) 4 (Lres m)) [2;v] [Tp] (openTrain Short (next_size p-1) h R).
End lin3e365_start.

Module lin3e365_merge.
Import lin3e35_kap lin3e359_end lin3d25_train lin3d28_dd.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition suffix12 m R h := train Short (next_size (P0K (S m+2))) h R.
End lin3e365_merge.

Module lin3e366_join.
Import lin3d25_train lin3e35_kap lin3e51_wake lin3d28_dd lin3e209_supply lin3e359_end lin3e233_mark lin3e233_train lin3e222_child lin3e222_guard
 lin3e366_train lin3e365_merge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition spanD ka:= next_size (P0K ka)-2.
Definition depthD ka:=sizeD (above ka) (spanD ka).
Lemma scalesD ka : scales3 (above ka) (spanD ka).
Proof. unfold scales3,above,childWidth,PK,spanD,next_size,end_size,tsize,P0K. lia. Qed.
Lemma shapeD m R h : suffix12 m R h =
 train Short (S (S (spanD (S m+2)))) h R.
Proof.
 unfold suffix12. f_equal. unfold spanD,next_size. lia.
Qed.
Lemma depth_formula ka : 5*depthD ka=13*next_size (P0K ka)+20.
Proof. unfold depthD,sizeD,z3,above,childWidth,spanD,next_size,end_size,tsize,PK. lia. Qed.
End lin3e366_join.

Module lin3e371_drain.
Import lin3e224_cross lin3e371_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition throughD ka z := endHeight (qHigh ka) z.
End lin3e371_drain.

Module lin3e373_return.
Import lin3e230_fire lin3e366_train.
Local Open Scope nat_scope.
Definition jumpSize ka e:=sizeD (third ka) (e-2).
End lin3e373_return.


Module lin3e225_gap.
Import lin3b1_jump lin3e35_kap lin3e20_zone lin3e104_cst lin3e92_inv lin3e212_cost lin3e220_merge lin3e220_branches lin3e220_choice lin3e38_l1c
 lin3e222_child lin3e38_sz lin3e223_place lin3e223_return.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma shrink_merge ka i j w :
 (3<=ka)%nat -> 0<=remT ka i j ->
 (residueM ka i j w<=w)%nat.
Proof.
 intros K V. pose proof (merge_floor _ (szPL ka 0 K) _ V) as B.
 change (4^Z.of_nat (PEof (PK ka))<billM ka i j) in B.
 unfold residueM,remain,signedM. lia.
Qed.
Lemma shrink_upper ka s g e :
 (3<=ka)%nat -> (s<=2*LpN (above ka))%N ->
 (upperRemainder ka s g e<=g)%nat.
Proof.
 intros K V. rewrite upperSize in V.
 destruct (expense_limit _ _ (regP2 ka K) V) as (U & _).
 pose proof (ccU_K ka K) as C. pose proof (LpN_lin (2*PK ka+3)).
 unfold upperRemainder,gapUpper,upperCost,afterChild,upperP in *. lia.
Qed.
End lin3e225_gap.

Module lin3e206_toll.
Import lin3e35_kap lin3e17_any lin3e93_sweep lin3e197_dash lin3e91_chain.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition credit m :=
 let p := P0K (S (S m)+2) in
 rowPrice m + 3*p4 (S (wide p)).
End lin3e206_toll.

Module lin3e358_entry.
Import lin3r_rules lin3e35_kap lin3e96_ind lin3e91_chain lin3e206_toll lin3c3_marker lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition room_after m gd d :=
 3*p4 (S (lin3e197_dash.wide (P0K (S (S m)+2))))+d<=Z.of_nat gd.
(* Every returning suffix begins with the same six-cell marker.
   The extra credit is unchanged by the common stop. *)
Theorem paid_death m a tail d :
 (exists X,lin3e25_body.Fin X /\ tail=mk6 *> X) ->
 0<=d -> credit m+d<=Z.of_N a ->
 exists gd,lin3d38_level0.Barr0
   (lin3e23_body.retS (List.map N.to_nat (lin3e84_seq.pinchK m)) ([S0]^^(N.to_nat a) *> tail)) -[tm]->+
   DthAt (S m) false gd tail /\
   Z.of_nat gd<=Z.of_N a /\ room_after m gd d.
Proof.
 intros (X & F & ->) D A.
 assert (J:rowPrice m<=Z.of_N a).
 { unfold credit in A. pose proof (four_pos (S (lin3e197_dash.wide (P0K (S (S m)+2))))). lia. }
 destruct (pinch_death m a 0 X J F) as (gd & E & R).
 pose proof (turn_pos m) as C. destruct (start_pos (S m)) as (V0 & U0).
 exists gd. split;[exact R|]. split;[clear -E C V0 U0;unfold rowPrice,startPrice in E;cbv zeta in E;lia|]. unfold room_after,credit in *. lia.
Qed.

Lemma nonnegative_scale k : 0<=3*p4 k.
Proof. pose proof (four_pos k). lia. Qed.
End lin3e358_entry.

Module lin3e366_ends.
Import List lin3d25_train lin3e51_wake lin3d28_dd lin3e111_marg lin3e714_read lin3e714_reserve lin3e105_skel lin3r_rules lin3r_round lin3e126_read
 lin3e216_room lin3e213_contact lin3e214_end lin3e203_ret lin3e233_mark lin3e233_train lin3e233_middle lin3e233_word lin3e366_train lin3e366_drop
 lin3e371_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
(* A register that has not crossed anything yet has a wide margin. *)
Lemma middle_margin q p I : (p+6<=q)%nat -> middle q I -> margin 5 (p4 (S p)) K1 1 q (bres I) (firstOdd q I).
Proof.
 intros A [L U]. split;[repeat split;left;exact (conj (bres_lt I) eq_refl)|]. exists (p4 q/2).
 pose proof (compare_p4 (6+p) q ltac:(lia)) as C. rewrite p4plus in C. change (p4 6) with 4096 in C. pose proof (four_pos p).
 split;[split;lia|]. unfold zl,firstOdd,lin3xs6_rel.dn,lin3xs6_rel.nu,lin3xs6_rel.keep. cbn [isV]. rewrite !fourS. lia.
Qed.
Lemma loose_margin q p D : (9<=p)%nat -> (p+4<=q)%nat -> p4 q<=2*D<3*p4 q -> margin 5 (p4 p) KE 0 q (bres (value q D)) (KE,[],q,value q D).
Proof.
 intros P A B. split;[repeat split;left;exact (conj (bres_lt _) eq_refl)|]. exists (p4 q/3).
 pose proof (compare_p4 (4+p) q ltac:(lia)) as C. rewrite p4plus in C. change (p4 4) with 256 in C. pose proof (four_pos p).
 pose proof (base_range q) as E. pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as L. rewrite <-p4_eq in L.
 split;[left;unfold value;split;lia|]. unfold zl,lin3xs6_rel.dn,lin3xs6_rel.nu,lin3xs6_rel.keep. cbn [isV]. lia.
Qed.
Lemma short_fee p q : (10<=p)%nat -> (q<=3*p+8)%nat -> BQ (q+p)<=2*p4 p-2.
Proof. intros P Q. pose proof (scale_square p P). unfold BQ,passesZ. nia. Qed.
(* The register at a loose row, before a rear that ends in Dv. *)
Theorem loose_death q p D B l f r c : let e:=endHeight q p in (10<=p)%nat -> (p+3<=q<=3*p)%nat ->
 p4 q<=2*D<3*p4 q -> Z.of_nat B<=256*p4 q -> power e<=Z.of_nat f ->
 holding (KE,[],q,value q D) B l (train Wide p f r) c ->
 exists y b,(p4 (S e)<=Z.of_nat y<=16*p4 e /\ Z.of_nat f-power e<=Z.of_nat b<=Z.of_nat f) /\
 c -[tm]->* lin3t_round.CHr l [2%nat;y] [Tp] (openTrain Short (e-1) b r).
Proof.
 intros e P Q Mid M Pay H. pose proof (base_range q). pose proof (four_pos q).
 pose proof (scale_square p P). assert (A:p4 e=4*(p4 q*p4 p)) by (unfold e,endHeight;rewrite fourS,Nat.add_comm,p4plus;ring).
 pose proof (Z.mul_le_mono_nonneg_l 1000 (p4 p) (p4 q) ltac:(lia) ltac:(nia)).
 replace e with (1+(q+p))%nat in * by (unfold e,endHeight;lia).
 destruct (train_death 5 (p-1) KE 0 q _ _ p Wide KE 1 B l f r c ltac:(lia) ltac:(lia) ltac:(discriminate) ltac:(lia) (short_fee p q P ltac:(lia))
   (loose_margin q (p-1) D ltac:(lia) ltac:(lia) Mid) ltac:(unfold value,lower;lia) (fun _=>eq_refl) Pay H) as (y & b & (Y & G) & Run).
 exists y,b. split;[split;[lia|exact G]|exact Run].
Qed.
(* The register at the turn of the last row, before a rear that ends in Db. *)
Theorem turn_death q p I B l f r c : let e:=sizeD q p in scales3 q p -> middle q I ->
 Z.of_nat B<=8*p4 q -> power e<=Z.of_nat f ->
 holding (firstOdd q I) B l (train Short (S (S p)) f r) c ->
 exists y b,(p4 (S e)<=Z.of_nat y<=16*p4 e /\ Z.of_nat f-power e<=Z.of_nat b<=Z.of_nat f) /\
 c -[tm]->* lin3t_round.CHr l [2%nat;y] [Tp] (openTrain Wide (e-1) b r).
Proof.
 intros e (P & Q & Q3) Mid M Pay H. pose proof (compare_p4 (2+q) e ltac:(unfold e,sizeD,z3;lia)) as C. rewrite p4plus in C. change (p4 2) with 16 in C.
 replace e with (3+(q+S (S p)))%nat in * by (unfold e,sizeD,z3;lia).
 destruct (train_death 5 (S p) K1 1 q _ _ (S (S p)) Short KV 3 B l f r c ltac:(lia) ltac:(lia) ltac:(discriminate) ltac:(lia) (short_fee (S (S p)) q ltac:(lia) ltac:(lia))
   (middle_margin q p I ltac:(lia) Mid) eq_refl (fun _=>eq_refl) Pay H) as (y & b & (Y & G) & Run).
 exists y,b. split;[split;[lia|exact G]|exact Run].
Qed.
End lin3e366_ends.

Module lin3e370_initial.
Import lin3e35_kap lin3e20_zone lin3e209_supply lin3e223_place lin3e366_join lin3e366_train lin3e233_train lin3e359_end.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma wideD ka : upperP ka+5<=depthD ka.
Proof.
 unfold depthD,sizeD,z3. rewrite upperSize. unfold spanD,next_size,end_size,tsize,upperP,Pnx,PK. lia.
Qed.
End lin3e370_initial.

Module lin3e473_tower.
Import lin3e35_kap lin3e20_zone lin3e209_supply lin3e223_place lin3e224_cross lin3e203_ret lin3e371_end lin3e371_drain lin3e366_join lin3e359_end
 lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma tower_formula ka : 5*throughD ka (depthD ka)=29*next_size (P0K ka)+45.
Proof.
 pose proof (depth_formula ka). unfold throughD,endHeight,qHigh,upperP,Pnx,PK,next_size,end_size,tsize in *. lia.
Qed.
Local Opaque power P0K PK depthD.
(* A gap that pays for a visit at the height m pays for the first train and twice for the second. *)
Lemma enough_depth ka m : throughD ka (depthD ka)+3<=m ->
 (0<=power (next_size (P0K ka)) /\ 0<=power (depthD ka) /\ power (next_size (P0K ka))+2*power (depthD ka)<=3*p4 m)%Z.
Proof.
 intro H. pose proof (tower_formula ka). pose proof (lin3e366_join.depth_formula ka).
 Local Transparent power. unfold power. rewrite <-!p4_eq.
 pose proof (compare_p4 (next_size (P0K ka)+3) m ltac:(lia)). pose proof (four_pos (next_size (P0K ka)+3)).
 pose proof (compare_p4 (depthD ka+3) m ltac:(lia)). pose proof (four_pos (depthD ka+3)). lia.
Qed.
Local Opaque p4 depthD throughD P0K.
End lin3e473_tower.

Module lin3e499_contact.
Import lin3e216_room lin3e104_cst lin3e223_place lin3e224_cross lin3e38_fin lin3e225_short lin3e498_band lin3e93_sweep.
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
End lin3e499_contact.

Module lin3e500_price.
Import lin3e38_sz lin3e223_place lin3e224_cross lin3e38_fin lin3e225_short lin3e498_band lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma incoming_band ka d y :
 (3<=ka)%nat -> highBand ka d -> Z.of_nat y<=120*p4 (qHigh ka) ->
 Z.of_nat (upperMass ka d y)<=256*p4 (qHigh ka).
Proof.
 intros K (L & B & _) Y. rewrite high_eq in Y |- *.
 apply (lin3e220_merge.merged_bound (upperP ka) d y (regP2 ka K));[unfold lo2K in L;lia|unfold D02K in B;lia|exact Y].
Qed.
End lin3e500_price.

Module lin3e373_cost.
Import lin3e223_place lin3e20_zone lin3e35_kap lin3e222_child lin3e233_mark lin3e233_train lin3e230_fire lin3e366_train lin3e371_drain lin3e371_end
 lin3e224_cross lin3e366_join lin3e359_end lin3e209_supply lin3e222_guard.
Local Open Scope nat_scope.
Lemma scales_jump ka :
 scales3 (third ka) (throughD ka (depthD ka)-2).
Proof.
 unfold scales3,throughD,endHeight,qHigh,depthD,sizeD,z3,above,childWidth,
   spanD,next_size,end_size,tsize,third,upperP,Pnx,PK. lia.
Qed.
End lin3e373_cost.

Module lin3e308_factor.
Import lin3e92_inv lin3e308_gate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem three_amounts ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 amount ka (i+2) (S t) = 1021*amount ka i t /\
 amount ka (i+4) (S t) = 256*1021*amount ka i t /\
 amount ka (i+6) (S (S t)) = 1021*256*1021*amount ka i t.
Proof.
 intros K E. unfold expOK in E.
 replace (i+6)%nat with (i+4+2)%nat by lia.
 replace (i+4)%nat with (i+2+2)%nat by lia.
 rewrite (amount_next ka (i+2+2) (S t)), (amount_two ka (i+2) (S t)), (amount_next ka i t); try (unfold expOK;lia).
Qed.
End lin3e308_factor.

Module lin3e308_test.
Import lin3e221_full lin3e221_blocks lin3e83_law lin3e134_tok lin3e221_blocks lin3e223_cycle lin3e92_inv lin3e308_gate lin3e308_factor.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma four_valid ka i t : valOKh ka i (2+t) ->
 forall x y, (4*i+8*y<=4*x+8*t)%nat -> valOKh ka x (2+y).
Proof.
 unfold lin3e92_crossz.valOK. lia.
Qed.
Theorem gates_test ka i t : (3<=ka)%nat -> valOKh ka i (2+t) ->
 (gates ka i t <-> 160*1021*256*1021*amount ka i t < 2^pK ka).
Proof.
 intros K E. pose proof (four_valid ka i t E) as V.
 destruct (three_amounts ka i t K (valOKh_exp ka K _ _ E)) as (B & C & D).
 pose proof (V (i+4)%nat (S t) ltac:(lia)) as H.
 unfold gates. rewrite !merge_amount by (try exact K;apply V;lia).
 unfold enables. rewrite (cross_Y ka K (i+4) (2+S t) (valOKh_exp ka K _ _ H)).
 fold (amount ka (i+4) (S t)). rewrite B,C,D.
 split.
 - intros (_ & _ & _ & L). lia.
 - intro L. split;[lia|]. split;[lia|]. split;[split;[exact H|lia]|lia].
Qed.
(* The price grows from the fourth merge to the next contact. So a root
   whose next contact is accepted has paid for its whole turn. *)
(* A crossing accepted behind a merge shows that the merge was paid. *)
Lemma cross_pays ka i t : (3<=ka)%nat -> valOKh ka i (2+t) -> enables ka (i+2) t -> mergeOK ka i t.
Proof.
 intros K V (_ & E). apply (proj2 (merge_amount ka i t K V)).
 pose proof (valOKh_exp ka K _ _ V) as X.
 apply (proj1 (cross_Y ka K (i+2) (2+t) ltac:(unfold expZ,lin3e92_inv.expOK in *;lia))) in E.
 rewrite (lin3e105_model.Yq_shift ka i _ X) in E.
 pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)) as Pos. unfold amount. lia.
Qed.
Lemma full_paid ka i t : (3<=ka)%nat -> fullGates ka i t -> mergeOK ka i t /\ mergeOK ka (i+2) (S t).
Proof.
 intros K (A & (B & _) & C & _). split.
 - exact (cross_pays ka i t K (proj1 A) (enable_down ka (i+2) (S t) (2+t) K B ltac:(lia))).
 - apply (cross_pays ka (i+2) (S t) K (proj1 B)). replace (i+2+2)%nat with (i+4)%nat by lia. exact C.
Qed.
Lemma next_paid ka i t : (3<=ka)%nat -> fullGates ka i t -> enables ka (i+8) (S (S t)) -> gates ka i t.
Proof.
 intros K F E. destruct (full_paid ka i t K F) as (A & B). destruct F as (_ & _ & C & (D & _)).
 split;[exact A|]. split;[exact B|]. split;[exact C|].
 apply (cross_pays ka (i+6) (S (S t)) K (proj1 D)). replace (i+6+2)%nat with (i+8)%nat by lia. exact E.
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
 (1<=r)%Z -> (0<=X)%Z -> 21<=q ->
 paidEnd m q -> margin r X k h q b s ->
 exists Hd I,s=(k,Hd,q,I) /\ length Hd=h /\
  (12*Z.of_nat q+12<=I+hv Hd*p4 (S q))%Z /\
  (credit m+3*p4 (q-16)+4*Z.of_nat q+6 <=
   I+Z.of_nat h*p4 (S q) <= 2*p4 (S q))%Z.
Proof.
 intros R A Q C F. unfold paidEnd in C.
 destruct (lin3xs6_rel.margin_window r X k h q b s R A F) as (Hd & I & -> & L & H & W & M).
 pose proof (lin3xs6_rel.reserve_value X k q _ A Q M).
 pose proof (lin3e93_sweep.fourS q).
 exists Hd,I. split;[reflexivity|]. split;[exact L|].
 assert (P:(0<=p4 (q-16))%Z) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 subst h. destruct (hok_cases _ H) as [->|[->| ->]];cbn [hv length] in *;lia.
Qed.
End lin3e740_test.

Module lin3e472_cost.
Import lin3b1_jump lin3e56_memo lin3e72_ind lin3e65_const lin3e35_kap.
Local Open Scope Z_scope.
Definition ceiling m :=
 let p:=lp (seqL m) in let q:=lp (seqL (S m)) in let t:=P0K (S (S m)+2) in
 5*(4^(2*Z.of_nat p+6))^2+16*4^Z.of_nat q+178*aL (S (S m))+53+
 20*4^Z.of_nat t+7936*16^Z.of_nat q+6*Z.of_nat q+20+
 3*4^(2*Z.of_nat t+2).
Lemma lbound p : Z.of_N (LpN p)<=2*4^Z.of_nat p.
Proof.
 pose proof (lin3e123_chk.LpN_6 p) as E.
 pose proof (Z.pow_nonneg 4 (Z.of_nat p) ltac:(lia)). lia.
Qed.
End lin3e472_cost.

Module lin3e742_upper.
Import lin3e56_memo lin3e72_ind lin3e84_seq lin3e69_lci lin3e196_num lin3e206_toll lin3e197_dash lin3e91_chain lin3e35_kap lin3e93_sweep
 lin3e472_cost.
Local Open Scope Z_scope.
Lemma all_credit m : credit m<=ceiling m.
Proof.
 pose proof (proj2 (both_tA m)) as A.
 pose proof (Z.pow_nonneg 16 (Z.of_nat (lp (seqL (S m)))) ltac:(lia)). pose proof (lin3e22_fam.EvEOf_le (lp (seqL (S m))) (lin3e74_cyc.visitX (S (S m)) 0)). pose proof (lin3e79_room.KdU_bnd (P0K (S (S m)+2)) ltac:(unfold P0K;lia)).
 pose proof (lbound (lp (seqL (S m)))). pose proof (lbound (P0K (S (S m)+2))).
 unfold credit,ceiling,rowPrice,startPrice,lin3e74_cyc.visitV. rewrite turn_val. unfold LN_,wide. cbv zeta. rewrite p4_eq.
 unfold scale,lin3e16_child.FF in A.
 replace (Z.of_nat (2*lp (seqL m)+4+2)) with (2*Z.of_nat (lp (seqL m))+6) in A by lia.
 replace (Z.of_nat (S (2*P0K (S (S m)+2)+1))) with (2*Z.of_nat (P0K (S (S m)+2))+2) by lia.
   lia.
Qed.
End lin3e742_upper.

Module lin3e365_bound.
Import lin3e35_kap lin3e209_supply lin3e216_room lin3e20_zone lin3e359_end lin3e213_pair lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma available ka v :
 let q:=next_size (P0K ka) in let z:=sizeM ka in
 Z.of_nat v<=3*p4 (S q) -> Z.of_nat v<=p4 z*p4 z.
Proof.
 intros q z V. rewrite <-p4plus.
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


Module lin3e483_join.
Import lin3e203_ret lin3r_rules lin3r_round lin3e35_kap lin3e205_turn lin3e360_gap lin3e360_pair lin3k_phi lin3e494_front lin3e212_merge lin3e83_law
 lin3e93_sweep lin3e360_lower lin3e9_inv lin3e484_cash lin3e484_pre lin3e51_blife lin3e136_gap lin3e216_room lin3c3_marker lin3e451_pairs lin3e96_ind.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The first pair has enough space to close a long train.  The next pair
   reaches the same point with the shorter gap used for a collision. *)
Lemma initial_gap ka i v :
 3<=ka -> i<=12*ka -> (64*p4 (baseE ka)<=Z.of_nat v)%Z ->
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
   pose proof (room_le ka i K J) as T.
   pose proof (compare_p4 (S (P0K ka)) q ltac:(unfold q,baseE;lia)) as M.
   pose proof (p4_Lp (q-1)) as L. replace (S (q-1)) with q in L by lia.
   pose proof (four_pos (P0K ka)). rewrite fourS in T,M.
   unfold b,leftE,exitCost. fold q. rewrite fourS. lia. }
 exists b. split;[exact (proj1 B)|]. split;[lia|]. split;[tauto|].
 pose proof (old_backoff ka i K).
 pose proof (back_cost q Q).
 pose proof (closing_gap (q-1) ltac:(lia)) as G. rewrite UKg_fresh in G by lia.
 replace (PK ka) with (q-1) by (unfold q,baseE,PK;lia).
 unfold paid_gap. unfold leftE,exitCost in B. unfold q in *. lia.
Qed.
(* Closing the first pair leaves an ordinary placement, with an
   empty stripe and the entire rear still available. *)
Theorem first_placement m i v :
 let ka:=S m+2 in
 i<=12*ka -> (64*p4 (baseE ka)<=Z.of_nat v)%Z ->
 exists b, Z.of_nat b=leftE ka i v /\ b<=v /\
 (16*p4 (baseE ka)<=Z.of_nat b /\ Z.of_nat v<=Z.of_nat b+16*p4 (baseE ka))%Z /\
 forall r, lin3t_round.CHr (leftFrom ka i (Lres m)) [2;v] [Tp] r -[tm]->+
 placed ka i 0 (leftFrom ka (i+2) (Lres m)) b (mk6 *> r).
Proof.
 intros ka J V. assert (H:3<=ka) by (unfold ka;lia).
 destruct (initial_gap ka i v H J V) as (b & E & B & Bound & Pay).
 exists b. split;[exact E|]. split;[exact B|]. split;[exact Bound|].
 intros r. rewrite (left_pair ka i _ H) by (apply lin3e78_old.early_fits;lia). set (l:=leftFrom ka (i+2) (Lres m)).
 pose proof (wipe_at ka i v _ l r H (lin3e78_old.early_fits ka (S i) H ltac:(lia)) Pay) as First.
 eapply progress_evstep_trans;[apply bare_rear;[pose proof (four_pos (baseE ka));lia|exact First]|].
 pose proof (close K1 (PK ka) b (ls l [2;Z.to_nat (tok1 ka i)]) (mk6 *> r) ltac:(unfold PK;lia)) as Close.
 unfold placed,walkS. change (stripe ka i 0) with [Z.to_N (tok1 ka i)].
 cbn [btoks flat_map app]. rewrite !Nat2N.id,Z_N_nat.
 replace (6*Lp (PK ka)+2) with (S (S (6*Lp (PK ka)))) by lia. exact Close.
Qed.
End lin3e483_join.

Module lin3e491_mass.
Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e190_merge lin3e216_room lin3e20_zone lin3e115_entry lin3e92_inv lin3e222_child
 lin3e222_guard lin3e220_merge lin3e213_pair lin3e104_cst lin3e214_ceiling lin3e239_cells lin3e39_sz lin3e222_values lin3e220_choice lin3e16_child
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma ascent_band ka i w s n e G : (3<=ka)%nat ->
 bandR ka i 3=true -> 0<=signedM ka i 3 w ->
 childNumbers ka i 3 w s n e -> 4*Z.of_N G<=p4 (above ka) ->
 Z.of_nat (mass (FO (above ka) t1) s (N.to_nat n) (N.to_nat G))<=8*p4 (above ka).
Proof.
 intros H R D (_ & Fe & _ & M) B.
 unfold bandR in R. apply Z.leb_le in R.
 set (p:=PK ka) in *.
 assert (K:(5<=p)%nat) by (unfold p,PK;pose proof (PZ ka H);pose proof (lZ ka H);lia).
 pose proof (tight_ceiling p (szPL ka 0 H) (remT ka i 3) K ltac:(lia)) as U.
 change (4*billM ka i 3<5*4^Z.of_nat (sizeM ka)) in U.
 unfold signedM in D. rewrite <-p4_eq in U,R.
 pose proof (OGPE_R p (proj1 (szPL ka 0 H))) as E.
 pose proof (lin3e17_law.LpN_Z p) as L. rewrite <-p4_eq,fourS in L.
 pose proof (compare_p4 (sizeM ka) (above ka) ltac:(unfold above,childWidth,sizeM,PEof;lia)).
 pose proof (compare_p4 (childWidth ka+2) (above ka) ltac:(unfold above;lia)) as F.
 rewrite p4_eq in F at 1. fold (FF (childWidth ka)) in F.
 pose proof (lin3e38_lvk.p4_lin (above ka) ltac:(unfold above,childWidth;lia)) as V. rewrite <-p4_eq in V.
 assert (P:(childWidth ka<=above ka)%nat) by (unfold above;lia).
 unfold childMass3,gainM,psiIn in M. fold p in M.
 unfold mass. rewrite !Nat2Z.inj_add,odd_cells. rewrite lin3e16_child.cellsFN_O in M.
 assert (T:(p<=above ka)%nat) by (unfold above,childWidth,p;lia).
 pose proof (compare_p4 (S p) (above ka) ltac:(unfold above,childWidth,p;lia)) as Q. rewrite fourS in Q. lia.
Qed.
End lin3e491_mass.

Module lin3e607_parent.
Import lin3e407_stack lin3e197_dash lin3e35_kap lin3e36_res lin3e96_ind lin3d25_train lin3d28_dd lin3e451_pairs lin3e366_drop lin3e216_room
 lin3h17_parent lin3e136_gap lin3e93_sweep.
Local Open Scope nat_scope.
Theorem initial_parent m gd R d src :
 let ka:=S m+2 in let p:=P0K ka in
 (0<=d)%Z -> (3*p4 (S (wide p))+d<=Z.of_nat gd)%Z -> src = DthAt m false gd R -> regular_window m R d gd src.
Proof.
 intros ka p D Room ->. assert (K:3<=ka) by (unfold ka;lia). assert (P:N.to_nat 487<=p) by (unfold p;pose proof (PZ ka K);pose proof (lZ ka K);lia).
 destruct (line_exit m false) as (U & n & s & B & O & (M & L) & (B4 & Bs) & Run). fold ka p in O,M,Bs,Run. destruct (Run gd R) as (x & e & X & Start & Hold). clear Run.
 pose proof (compare_p4 (6+p) (wide p) ltac:(unfold wide;lia)) as C. rewrite p4plus in C. change (p4 6) with 4096%Z in C. pose proof (four_pos p) as Zp.
 pose proof (compare_p4 4 (p-3) ltac:(lia)) as Big. change (p4 4) with 256%Z in Big. rewrite fourS in Room. change (2*p+1) with (wide p) in M.
 destruct (register_dies 5 _ K1 _ _ s B _ gd R e ltac:(lia) Big M L ltac:(clear - Room D C Zp;lia) Hold) as (y & g & ((Y1 & Y2) & G1 & G2) & Res & Die).
 destruct (Res ltac:(lia)) as (Y4 & _). rewrite fourS in Y1. pose proof (lin3e123_tg.BQ_ge (wide p)) as Bw.
 destruct (back_to_parent ka 0 U n x y K ltac:(lia) O X ltac:(fold p;rewrite fourS;clear - Y1 C Zp;lia) (leftFrom ka 2 (Lres m)) (openTrain Long (wide p-1) g R)) as (u & h & Ub & Hb & H4 & Back).
 fold p in Ub,Hb. rewrite fourS in Hb. exists u,h,g. split;[exact Ub|]. fold ka p. rewrite fourS. split;[split;[clear - Hb Y1 Y2 Bs C Zp Bw;lia|rewrite H4;cbn [tofs] in Y4;clear - Y4 B4;lia]|].
 split;[clear - G1 Room;lia|]. split;[clear - G2;lia|]. exact (progress_evstep_trans _ _ _ _ Start (evstep_trans _ _ _ _ Die Back)).
Qed.
End lin3e607_parent.
