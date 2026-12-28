(* 21 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e112_to_e216_room e115_to_e211_gate e121_to_e202_path e12_to_e12_place e137_to_e293_walk
 e15_to_e17_bval e197_to_e356_size e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e227_to_e373_lift e26_to_e34_link e33_to_e509_amount
 e35_to_e702_origin e360_to_e496_extra e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e508_to_e510_size e74_to_e96_ind e83_to_e105_model
 e89_to_e493_accept e89_to_e701_range e9_to_e16_pi r2_to_r6_sym.
From L3 Require lin3e509_window.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e495_odd.
Import lin3e83_law lin3e224_balance lin3e224_class lin3e35_kap lin3e37_lean lin3e38_cyc.
Local Open Scope Z_scope.
Lemma odd_product x y : Z.Odd x -> Z.Odd y -> Z.Odd (x*y).
Proof.
 intros [a A] [b B]. exists (2*a*b+a+b). rewrite A,B. ring.
Qed.
Lemma odd_power x n : Z.Odd x -> Z.Odd (x^Z.of_nat n).
Proof.
 intro H. induction n as [|n IH].
 - exists 0. reflexivity.
 - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. apply odd_product;assumption.
Qed.
Lemma even_power e : 1<=e -> Z.Even (p2 e).
Proof.
 intro H. exists (2^(e-1)). rewrite p2_pow.
 replace e with (Z.succ (e-1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity.
Qed.
Lemma odd_Bq ka : Z.Odd (5*Bq ka-1).
Proof.
 unfold Bq. cbv zeta. assert (P:0<=pK ka) by (unfold pK;lia).
 destruct (even_power (3*pK ka+7) ltac:(lia)) as [a A].
 destruct (even_power (2*pK ka+5) ltac:(lia)) as [b B].
 destruct (even_power (pK ka+2) ltac:(lia)) as [c C].
 exists (5*(15*a+3*b-c)-1). lia.
Qed.
Lemma odd_magnitude ka : Z.Odd (magnify ka).
Proof.
 assert (E:Z.Even (upperSlope ka)).
 { unfold upperSlope.
   exists (FFK ka*(266863875*AvK ka-1046525) - 1021*64*4^Z.of_nat (PK ka)+2). ring. }
 destruct E as [s E]. unfold magnify. apply odd_product;[exists 133955712;reflexivity|].
 exists (133955712+255*267911425*s). lia.
Qed.
Lemma odd_cut a b c : 0<=a -> Z.Odd c -> (2^b | c*2^a) -> b<=a.
Proof.
 intros A [k K] [u U]. destruct (Z_le_dec b a);[assumption|].
 replace b with ((b-a-1)+1+a) in U by lia.
 rewrite !Z.pow_add_r in U by lia.
 assert (E:c=2*(u*2^(b-a-1))).
 { apply (Z.mul_reg_r _ _ (2^a));[apply Z.pow_nonzero;lia|].
   rewrite U. change (2^1) with 2. ring. }
 lia.
Qed.
End lin3e495_odd.

Module lin3e495_class.
Import lin3e83_law lin3e92_inv lin3e9_inv lin3e27_geo lin3e224_class lin3e495_odd lin3e38_k2 lin3e39_inst.
Local Open Scope Z_scope.
Definition shift_exp i t := 4*Z.of_nat i-6-8*Z.of_nat t.
Definition upper_displacement ka i t :=
 vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t))).
Lemma upper_factor ka i t :
 (3<=ka)%nat -> 0<=shift_exp i t ->
 exists u,Z.Odd u /\ upper_displacement ka i t=u*2^shift_exp i t.
Proof.
 intros K T. unfold upper_displacement. rewrite factor_balance,(vv_tok ka K)
    by (unfold expOK;unfold shift_exp in T;lia).
 unfold Yq. rewrite p2_pow. replace (2+t-2)%nat with t by lia.
 exists (magnify ka*(17*1479*cqK ka*1021^Z.of_nat t*(5*Bq ka-1))).
 split;[|unfold shift_exp;ring].
 apply odd_product;[apply odd_magnitude|]. apply odd_product;[|apply odd_Bq].
 apply odd_product;[|apply odd_power;exists 510;reflexivity].
 apply odd_product;[exists 12571;reflexivity|]. unfold cqK.
 exists (43+15*uK ka). ring.
Qed.
Theorem upper_precision ka i t b :
 (3<=ka)%nat -> 0<=shift_exp i t -> 0<=b ->
 ((2^b | upper_displacement ka i t) <-> b<=shift_exp i t).
Proof.
 intros K T H. destruct (upper_factor ka i t K T) as (u & U & E).
 rewrite E. split;[apply odd_cut;assumption|].
 intro B. exists (u*2^(shift_exp i t-b)). rewrite <-Z.mul_assoc,<-Z.pow_add_r by lia.
 replace (shift_exp i t-b+b) with (shift_exp i t) by lia. reflexivity.
Qed.
Theorem upper_class_exact ka i t : (3<=ka)%nat -> 0<=shift_exp i t ->
 (balanced ka (remT ka i (2+t)) mod mZ (ka+5)=c2K ka <-> largeExp ka i t).
Proof.
 intros K T. split;[|apply upper_class;exact K].
 intro H. pose proof (hres2_K ka K) as V.
 set (M:=mZ (ka+5)) in *. assert (P:0<M) by apply mZ_pos.
 assert (D:(M | upper_displacement ka i t)).
 { apply Z.mod_divide;[lia|]. unfold upper_displacement,vL.
   rewrite Z.add_comm. rewrite Zplus_mod in V |- *.
   rewrite <- (Zmult_mod_idemp_r _ (lam2-1) M),H. exact V. }
 unfold M,mZ in D. change ((2^2)^Z.of_nat (S (ka+5)) | upper_displacement ka i t) in D.
 rewrite <-Z.pow_mul_r in D by lia.
 apply (proj1 (upper_precision ka i t (2*Z.of_nat (S (ka+5))) K T ltac:(lia))) in D.
 unfold shift_exp in D. unfold largeExp. lia.
Qed.
End lin3e495_class.

Module lin3e502_date.
Import Individual62 lin3e368_origin lin3e374_dates lin3e259_block.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition first_date ka := (ka-12)/8.
Lemma correct_date ka Q : first_date ka<=Q <-> ka<=19+8*Q.
Proof.
 unfold first_date. pose proof (Nat.div_mod (ka-12) 8 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (ka-12) 8 ltac:(lia)). lia.
Qed.
Lemma dated_indices Q :
 indexB false 2 Q=12+8*S Q /\ waitB false 2 Q=1+2*S Q.
Proof. unfold indexB,waitB,origin,indexAt,waitingAt,pairsAt. lia. Qed.
End lin3e502_date.

Module lin3e494_follow.
Import lin3r_rules lin3r_round lin3e35_kap lin3b1_jump lin3c3_marker lin3e89_tokj lin3e83_law lin3e92_inv lin3e9_inv lin3e484_both lin3e484_pre lin3e9_unit
 lin3e20_asc lin3s3_ret lin3e493_land lin3e494_front.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma next_gap ka i j : 4<=ka -> 2<=j -> 2*(S j)+4<=i+2<=12*ka ->
 (remT ka (i+2) (S j)=tokJ ka i j-6+4*remT ka (i+2) j-KR (PK ka))%Z.
Proof.
 intros K J I.
 pose proof (proj1 (early_data ka (i+2) j K J ltac:(lia))) as E.
 pose proof (proj1 (early_data ka (i+2) (S j) K ltac:(lia) ltac:(lia))) as F.
 pose proof (trail_law ka (i+2) _ 1 j _ J ltac:(lia) E) as T.
 replace (i+2-2) with i in T by lia.
 apply (f_equal (fun l=>nth 1 l 0%Z)) in T.
 change (KR (PK ka)+6-3*(tokJ ka i j-6+4*remT ka (i+2) j-KR (PK ka))=tokJ ka (i+2) (S j))%Z in T.
 lia.
Qed.
Theorem follow_from ka i t l G r :
 4<=ka -> 2*(2+t)+4<=i+2<=12*ka -> (2+t<=9 \/ 3*(2+t)<=i+2) -> (4096<=G)%N ->
 let a:=i+2 in let P:=PK ka in let z:=remT ka a (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z /\
 before_child ka a l (trail (each ka i t) G r) -[tm]->*
 Arr l (stripe ka a t) P s n (G-4) r.
Proof.
 revert G r. induction t as [|t IH];intros G r K I J H a P z s n;
 assert (HP:1<=P) by (unfold P,PK;lia).
 - change (2+0) with 2 in (value of z).
   destruct (early_data ka a 2 K ltac:(lia) ltac:(unfold a;lia)) as (T & [L _] & _).
   assert (Z:(0<=z)%Z) by (unfold z;lia).
   pose proof (proj1 (lin3e509_window.lower_window ka a 2 K ltac:(lia) ltac:(unfold a;lia) ltac:(lia))) as D.
   fold z P in D.
   destruct (lin3e15_inst.e9_child P HP _ D) as (B & _ & U & V & Run).
   rewrite Z2N.id in U,V by exact Z. rewrite <-(KR_KU _ HP) in U. fold s n in B,U,V,Run.
   split;[exact Z|]. split;[exact B|]. split;[lia|]. split;[exact V|].
   specialize (Run (ls l [2;Z.to_nat (amount ka a)]) G r H).
   replace (N.to_nat (Z.to_N z)) with (Z.to_nat z) in Run by lia.
   change (stripe ka a 0) with [Z.to_N (amount ka a)]. unfold Arr.
   change (btoks [Z.to_N (amount ka a)]) with [2;N.to_nat (Z.to_N (amount ka a))].
   replace (N.to_nat (Z.to_N (amount ka a))) with (Z.to_nat (amount ka a)) by lia.
   exact Run.
 - set (j:=2+t). set (x:=Z.to_N (tokJ ka i j)).
   destruct (old_token ka i j K ltac:(unfold j;lia) ltac:(unfold j;lia)) as [A X]. fold x in A,X.
   destruct (IH (x-2)%N (mk6 *> [S0]^^(N.to_nat G) *> r) K ltac:(lia) ltac:(lia) ltac:(lia))
     as (R & B & E & V & Run).
   fold a P j in R,B,E,V,Run.
   set (b:=exS P (Z.to_N (remT ka a j))) in *.
   set (c:=exN P (Z.to_N (remT ka a j))) in *.
   change (2+S t) with (S j) in (value of z).
   destruct (early_data ka a (S j) K ltac:(lia) ltac:(unfold a,j;lia)) as (_ & [L _] & _).
   assert (Z:(0<=z)%Z) by (unfold z;lia).
   pose proof (proj1 (lin3e509_window.lower_window ka a (S j) K ltac:(lia) ltac:(unfold a,j;lia) ltac:(unfold a,j;lia))) as D.
   fold z P in D.
   pose proof (next_gap ka i j K ltac:(unfold j;lia) ltac:(unfold j;lia)) as Y. fold a P z in Y.
   assert (F:(x-2-4-bOf (S P) b)%N=Z.to_N z) by (clear - A P V Y a b j x z;lia).
   rewrite <-F in D.
   destruct (lin3e15_inst.e9_unit P HP b c (x-2-4)%N G (ls l (btoks (stripe ka a t))) r B ltac:(lia) D H)
    as (S1 & _ & U & Q & Path).
   rewrite F in S1,U,Q,Path. rewrite Z2N.id in U,Q by exact Z.
   fold s n in S1,U,Q,Path. rewrite <-(KR_KU _ HP) in U.
   split;[exact Z|]. split;[exact S1|]. split;[(clear - A F P U V Y a b j n s x z;lia)|]. split;[exact Q|].
   rewrite extend_list,trail_join. eapply evstep_trans;[exact Run|].
   rewrite extend_stripe. unfold Arr. fold j.
   pose proof (proj1 (early_data ka a j K ltac:(unfold j;(clear;lia)) ltac:(unfold a,j;(clear - I;lia)))) as T. fold P in T.
   change (btoks (Z.to_N (tokJ ka a j)::stripe ka a t)) with
    ([2;N.to_nat (Z.to_N (tokJ ka a j))]++btoks (stripe ka a t)).
   rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka a j))) with (6+3*N.to_nat b+N.to_nat c) by (clear - E T;lia).
   exact Path.
Qed.
End lin3e494_follow.

Module lin3e494_place.
Import lin3e35_cst lin3e93_sweep lin3e223_place lin3e223_token lin3e496_fund lin3r_rules lin3r_round lin3k_phi lin3e35_kap lin3e17_val lin3e89_climb
 lin3e83_law lin3e92_inv lin3e9_inv lin3e9_unit lin3e212_merge lin3s3_ret lin3e486_front lin3e493_land lin3e494_front lin3e494_follow lin3e221_place
 lin3e12_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition placed ka i t l w r :=
 walkS l (stripe ka i t) (N.of_nat (6*Lp (PK ka)+2)) (trainS (PK ka) (N.of_nat w) r).
Definition returned ka i t l m r :=
 walkS l (stripe ka i t) (N.of_nat (5+m)) r.
Local Opaque Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e93_sweep.p4 lin3e223_place.upperP.
Theorem place_land ka a t G l r :
 4<=ka -> 2*(2+t)+4<=a+2<=12*ka -> (2+t<=9 \/ 3*(2+t)<=a+2) -> (4096<=G)%N ->
 let i:=a+2 in (0<=remT ka i (2+t))%Z /\ (KR (PK ka)-3*remT ka i (2+t)+6=tokJ ka i (2+t))%Z /\
 forall w, (3*Z.of_nat w=3*Z.of_N G+20-4*tokJ ka i (2+t))%Z ->
 lin3e484_pre.before_child ka i l (trail (each ka a t) G r) -[tm]->+ placed ka i (S t) l w r.
Proof.
 intros H I J B i.
 destruct (follow_from ka a t l G r H I J B) as (Y & S1 & U & D & P). fold i in Y,S1,U,D,P.
 pose proof (proj1 (early_data ka i (2+t) H ltac:(lia) ltac:(clear - I;lia))) as T.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 split;[exact Y|]. split;[clear - T;lia|]. intros w V.
 pose proof (KR_K ka ltac:(lia)) as E. fold p in E.
 assert (Pl:placeB p s (G-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[lia|exact S1|]. fold p. clear - V E T D B. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (stripe ka i t))) r
    ltac:(unfold p,PK;lia) Pl) as Q.
 rewrite dts_train in Q by (unfold p,PK;lia).
 eapply evstep_progress_trans;[exact P|].
 unfold placed. rewrite extend_stripe. unfold walkS,trainS. fold p.
 rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
    by (clear - T U;lia). exact Q.
Qed.
Theorem place_after ka a t X l r :
 4<=ka -> 2*(2+t)+5<=a+2<=12*ka -> (2+t<=9 \/ 3*(2+t)<=a+2) ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 let i:=a+2 in let w:=lowerGap ka i t X in
 (4098<=X)%N /\ (2*p4 (upperP ka)<=Z.of_nat w)%Z /\ (3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t))%Z /\
 lin3e484_pre.before_child ka i l (trail (each ka a t) (X-2) r) -[tm]->+ placed ka i (S t) l w r.
Proof.
 intros H I J A i w. destruct (lower_from_range ka i t X H I A) as (X0 & W & V). fold w in W,V.
 split;[exact X0|]. split;[exact W|]. split;[exact V|].
 apply (proj2 (proj2 (place_land ka a t (X-2)%N l r H ltac:(lia) J ltac:(lia)))). fold i. clear - V X0. lia.
Qed.
Theorem early_placement ka a t m l r :
 4<=ka -> 2*(2+t)+4<=a+2<=12*ka -> (2+t<=9 \/ 3*(2+t)<=a+2) -> sufficient ka m ->
 let i:=a+2 in let w:=gapAfter ka i t m in
 4100<=w /\ (Z.of_nat m-1=expense ka i t+Z.of_nat w)%Z /\
 returned ka a t (two_in ka a l) m r -[tm]->+ placed ka i (S t) l w r.
Proof.
 intros H J B M i w.
 destruct (place_land ka a t (N.of_nat (m+3)) l r H J B ltac:(unfold sufficient in M;lia)) as (Y & T & P). fold i in Y,T,P.
 destruct (can_place ka i t m M Y) as (W & V). fold w in W,V.
 split;[exact W|]. split;[exact V|].
 pose proof (stripe_wipe ka a t l (N.of_nat (m+3)) r H J) as Run.
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in Run by lia.
 refine (progress_trans _ _ _ _ Run (P w _)).
 pose proof (KR_K ka ltac:(lia)) as E. unfold expense,fixedCost in V. clear - T V E. lia.
Qed.
Local Transparent Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e93_sweep.p4 lin3e223_place.upperP.
End lin3e494_place.

Module lin3e494_step.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e20_zone lin3e212_merge lin3e213_pair lin3e115_entry
 lin3e216_room lin3e214_ceiling lin3e104_cst lin3e92_inv lin3e35_size lin3e220_merge lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e221_place
 lin3e493_land lin3e494_front lin3e494_follow lin3e486_front lin3e221_full lin3e494_place lin3e93_sweep lin3e509_window.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem stripe_merge ka a t w l r :
 4<=ka -> 2*(2+t)+4<=a+2<=12*ka -> (2+t<=9 \/ 3*(2+t)<=a+2) -> 4100<=w ->
 let i:=a+2 in let j:=2+t in
 exists rho m, paidM ka i j rho m /\
 placed ka a t (two_in ka a l) w r -[tm]->+ mergedM ka l (stripe ka i t) w r rho m.
Proof.
 intros H I J W i j.
 pose proof (hl_K ka ltac:(clear - H;lia)) as L.
 set (G:=(6*LpN (PK ka))%N).
 set (R:=trainS (PK ka) (N.of_nat w) r).
 pose proof (stripe_wipe ka a t l G R H I) as Q.
 destruct (follow_from ka a t l G R H I J ltac:(unfold G;clear - L;lia))
    as (Y & S1 & U & D & P).
 unfold G in Q,P.
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in Q by (rewrite LpN_eq;lia).
 fold i j in Y,S1,U,D,P.
 assert (J0:2<=j) by (unfold j;lia).
 assert (I0:2*j+4<=i<=12*ka) by exact I.
 destruct (proj2 (lower_window ka i j H J0 I0 J)) as [h Win].
 destruct (early_data ka i j H J0 I0) as (_ & _ & _ & A).
 destruct (merge_any ka i j h _ l (stripe ka i t) w r _ _ ltac:(lia) J0 eq_refl Win (band_wide _ _ _ A) W Y S1 U D)
    as (rho & m & M & Run).
 exists rho,m. split;[exact M|].
 exact (progress_trans _ _ _ _ Q (evstep_progress_trans _ _ _ _ P Run)).
Qed.
Lemma ample_band ka i t w z :
 3<=ka -> bandR ka i (2+t)=true -> S (sizeM ka)<=z ->
 (2*p4 z<=Z.of_nat w)%Z ->
 overOK ka i t w /\ (p4 z<=Z.of_nat (residueM ka i (2+t) w))%Z.
Proof.
 intros K H Q W. unfold bandR in H. apply Z.leb_le in H.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (ceiling (PK ka) (szPL ka 0 K) (remT ka i (2+t))
   ltac:(unfold PK;lia) ltac:(lia)) as M.
 change (2*billM ka i (2+t)<3*4^Z.of_nat (sizeM ka))%Z in M.
 rewrite <-p4_eq in M.
 pose proof (compare_p4 _ _ Q) as Y. rewrite fourS in Y.
 assert (N:5<=sizeM ka) by (unfold sizeM,PEof,PK;lia). pose proof (lin3e38_lvk.p4_lin _ N) as U.
 rewrite <-p4_eq in U. pose proof (proj1 (cOv_spec (sizeM ka))).
 unfold overOK,residueM,remain,signedM. lia.
Qed.
Theorem stripe_return ka a t w l r z :
 4<=ka -> 2*(2+t)+4<=a+2<=12*ka -> (2+t<=9 \/ 3*(2+t)<=a+2) ->
 S (sizeM ka)<=z -> (2*p4 z<=Z.of_nat w)%Z ->
 let i:=a+2 in let j:=2+t in
 (p4 z<=Z.of_nat (residueM ka i j w))%Z /\ sufficient ka (countM ka i j) /\
 placed ka a t (two_in ka a l) w r -[tm]->+
 returned ka i t l (countM ka i j) (frozenM ka i t w r).
Proof.
 intros H I J Z W i j. assert (K:3<=ka) by lia.
 pose proof (compare_p4 6 z ltac:(unfold sizeM,PEof,PK in Z;(clear - Z;lia))) as A.
 change (4096<=p4 z)%Z in A.
 destruct (early_data ka i j H ltac:(unfold j;lia) ltac:(unfold i,j;lia)) as (_ & [Y _] & _ & F).
 destruct (ample_band ka i t w z K F Z W) as (O & B).
 destruct (stripe_merge ka a t w l r H I J ltac:(lia)) as (rho & m & M & Run).
 fold i j in M,Run.
 destruct (choose_merge ka i j rho m w l (stripe ka i t) 0 r M ltac:(lia)) as (Q & _ & _ & _ & T).
 destruct (T O) as (_ & X). split;[exact B|]. split;[apply carry_funds;(first [clear - K Y i j; lia | clear - K; lia | clear - Y i j; lia | lia])|].
 exact (progress_trans _ _ _ _ Run (evstep_progress_trans _ _ _ _ Q X)).
Qed.
End lin3e494_step.

Module lin3e494_cycle.
Import lin3e35_cst lin3r_rules lin3e213_pair lin3e92_inv lin3e220_merge lin3e220_choice lin3e221_place lin3e493_land lin3e494_front lin3e486_front
 lin3e221_full lin3e494_place lin3e494_step lin3e222_guard lin3e222_child lin3e222_pair lin3e222_five lin3e38_cyc lin3e223_cycle lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque Z.of_nat N.of_nat lin3e93_sweep.p4.
Lemma placed_gap ka i t :
 4<=ka -> 2*(2+S t)+5<=i+2 -> i+4<=12*ka ->
 Z.of_nat (produced ka i t)=cycleGap ka i (2+t).
Proof.
 intros H I J. assert (K:3<=ka) by lia.
 destruct (early_data ka (i+2) (S (2+t)) H ltac:(lia) ltac:(lia)) as (_ & [A _] & _).
 assert (Y:(0<=remT ka (i+2) (S (2+t)))%Z) by lia.
 pose proof (carry_funds _ _ _ K Y) as F.
 destruct (early_data ka (i+4) (2+S t) H ltac:(lia) ltac:(lia)) as (_ & [B _] & _).
 destruct (can_place ka (i+4) (S t) _ F ltac:(lia)) as (_ & E).
 unfold produced,cycleGap. rewrite (UK_K ka K).
 unfold sufficient,countM in F. unfold countM,expense,fixedCost in E. unfold countM.
 replace (2+S t) with (S (2+t)) in E by lia.
 unfold gainM in F,E |- *. lia.
Qed.
Local Transparent Z.of_nat N.of_nat lin3e93_sweep.p4.
Theorem early_cycle ka i t W l r z :
 4<=ka -> 2*(2+S t)+5<=i+2 -> i+6<=12*ka -> (2+S (S t)<=9 \/ 3*(2+t)+1<=i) ->
 S (S (sizeM ka))<=z -> (2*p4 z<=Z.of_nat W)%Z ->
 let g:=cycleRear ka i t W in let w:=produced ka i t in
 let L:=two_in ka i (two_in ka (i+2) (two_in ka (i+4) l)) in
 (4100<=w /\ Z.of_nat w=cycleGap ka i (2+t)) /\
 (ccUK ka<=Z.of_nat g /\ p4 z<=2*Z.of_nat (afterChild ka g))%Z /\
 exists rho m, paidM ka (i+6) (S (S (2+t))) rho m /\
 placed ka i (S t) L W r -[tm]->+
 mergedM ka l (stripe ka (i+6) (S (S t))) w (olderGap ka g r) rho m.
Proof.
 intros H I J B U V g w L.
 destruct (stripe_return ka i (S t) W (two_in ka (i+2) (two_in ka (i+4) l)) r z
   H ltac:(lia) ltac:(lia) ltac:(lia) V) as (G & F & P).
 replace (2+S t) with (S (2+t)) in F,P,G by lia.
 destruct (pay_bound ka z g ltac:(lia) U G) as (D & R).
 destruct (early_placement ka (i+2) (S t) _ (two_in ka (i+4) l) (frozenM ka (i+2) (S t) W r) H
   ltac:(lia) ltac:(lia) F) as (A & _ & Q).
 replace (i+2+2) with (i+4) in A,Q by lia. fold w in A,Q.
 destruct (stripe_merge ka (i+4) (S (S t)) w l (olderGap ka g r) H
   ltac:(clear - I J;lia) ltac:(lia) A) as (rho & m & M & X).
 replace (i+4+2) with (i+6) in M,X by lia.
 replace (2+S (S t)) with (S (S (2+t))) in M by (clear;lia).
 split;[exact (conj A (placed_gap ka i t H I ltac:(lia)))|].
 split;[exact (conj D R)|]. exists rho,m. split;[exact M|].
 eapply progress_trans;[exact P|]. eapply progress_trans;[exact Q|exact X].
Qed.
End lin3e494_cycle.

Module lin3e497_norm.
Import lin3e94_reg lin3e92_inv lin3e33_lean lin3e35_hcr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma shift_direct ka i t :
 (3<=ka)%nat -> expOK i (2+t) ->
 remT ka (i+8) (2+S (S t))=T4 (crK ka) (remT ka i (2+t)).
Proof.
 intros K V.
 replace (2+t)%nat with (S t+1)%nat by lia.
 replace (2+S (S t))%nat with (S t+3)%nat by lia.
 symmetry. apply (T4_C ka K);[lia|unfold valOKh,expOK in *;lia].
Qed.
End lin3e497_norm.

Module lin3e497_balance.
Import lin3e92_inv lin3e9_unit lin3e38_l1c lin3e38_cyc lin3e222_child lin3e223_place lin3e223_token lin3e223_cycle lin3e223_eight lin3e224_balance
 lin3e224_rear lin3e480_prices lin3e492_band lin3e494_step lin3e494_cycle lin3e496_fund lin3e134_tok lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma direct_rear ka i t X : (4<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat ->
 3*p4 (upperP ka)<=Z.of_N X ->
 let g:=cycleRear ka i t (lowerGap ka i t X) in
 Z.of_nat (afterChild ka g)=outputGap ka (remT ka i (2+t)) (Z.of_N X).
Proof.
 intros K0 H U. assert (K:(3<=ka)%nat) by lia. destruct (lower_from_range ka i t X K0 ltac:(lia) U) as (_ & L & _).
 pose proof (proj2 (linear_price ka (i+2) (2+S t) K0 ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as M.
 exact (rear_at ka i t X K ltac:(unfold expOK;lia) L (fun Q=>ample_band _ _ _ _ _ K M Q L)).
Qed.
Lemma direct_data ka i t s m :
 (4<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat -> carryData ka i t s m ->
 let x:=remT ka i (2+t) in let X:=Z.of_N (bigToken s m) in
 3*p4 (upperP ka)<=X /\ 15*(X-6)=outputPsi ka x+5*outputMass ka x /\
 15*Z.of_N (bOf (above ka) s)=outputPsi ka x-15*psiO0K ka+15*uEcQK ka.
Proof.
 intros K0 H C. assert (K:(3<=ka)%nat) by lia. pose proof (placed_gap ka i t K0 ltac:(lia) ltac:(lia)) as W.
 destruct (cycle_bounds ka i (2+t) _ K0 ltac:(lia) ltac:(unfold expOK;lia) ltac:(lia) W) as (_ & O).
 exact (data_at ka i t s m K ltac:(unfold expOK;lia) W C (upper_from_bound _ _ _ _ _ _ K O C)).
Qed.
Theorem direct_balance ka i t j d s m u v :
 (4<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat -> (2*(2+d)+5<=j /\ j+6<=12*ka)%nat ->
 carryData ka i t s m -> carryData ka j d u v ->
 Z.of_nat (afterChild ka (newGap ka j d s m))-Z.of_N (bOf (above ka) u)=
 upperBalance ka (remT ka i (2+t)) (remT ka j (2+d)).
Proof.
 intros K H J A B. destruct (direct_data _ _ _ _ _ K H A) as (L & X & _). destruct (direct_data _ _ _ _ _ K J B) as (_ & _ & U).
 exact (balance_at ka _ _ _ _ _ _ _ ltac:(lia) X U (direct_rear _ _ _ _ K J L)).
Qed.
End lin3e497_balance.

Module lin3e500_amount.
Import Individual62 lin3e92_inv lin3e223_token lin3e223_place lin3e223_cycle lin3e224_rear lin3e497_balance lin3e224_balance lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition saved_amount ka i t :=
 let x:=remT ka i (2+t) in
 Z.to_N (6+(outputPsi ka x+5*outputMass ka x)/15).
Theorem saved_exact ka i t s m :
 (4<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat -> carryData ka i t s m ->
 bigToken s m=saved_amount ka i t.
Proof.
 intros H I C. destruct (direct_data ka i t s m H I C) as (_ & E & _).
 unfold saved_amount. cbv zeta. rewrite <-E.
 replace (6+15*(Z.of_N (bigToken s m)-6)/15) with (Z.of_N (bigToken s m)) by lia.
 symmetry. apply N2Z.id.
Qed.
Local Open Scope nat_scope.
Definition saved_gap ka i t :=
 cycleRear ka (i+8) (S (S t)) (lowerGap ka (i+8) (S (S t)) (saved_amount ka i t)).
Local Open Scope Z_scope.
Definition amount_ok ka i t :=
 let X:=Z.of_N (saved_amount ka i t) in let x:=remT ka i (2+t) in
 3*p4 (upperP ka)<=X /\ 15*(X-6)=outputPsi ka x+5*outputMass ka x.
Theorem amount_from_child ka i t s m :
 (4<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat ->
 carryData ka i t s m -> amount_ok ka i t.
Proof.
 intros K I C. unfold amount_ok. rewrite <-(saved_exact ka i t s m K I C).
 destruct (direct_data _ _ _ _ _ K I C) as (L & U & _). exact (conj L U).
Qed.
End lin3e500_amount.

Module lin3e525_young.
Import lin3r_rules lin3e221_loop lin3e222_child lin3e224_rear lin3e227_relay lin3e360_open lin3e9_unit lin3e494_front lin3e500_amount.
Local Open Scope nat_scope.
Definition young n Fb i t r c :=
 let ka:=level n in let b:=i+8 in let u:=S (S t) in let g:=lin3e500_amount.saved_gap ka i t in
 amount_ok ka b u /\
 exists s m, carryData ka b u s m /\
 (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s))%Z=balanceAt ka i t /\
 c=ascent ka (from_index (S n) Fb (i+16)) (stripe ka (b+6) (S (S u))) s m g r.
End lin3e525_young.

Module lin3h05_origin.
Import lin3e96_ind lin3e137_cnt lin3e223_place lin3r_rules lin3e20_zone lin3e221_loop lin3e223_cycle lin3e224_class lin3e224_margin lin3e227_relay
 lin3e368_origin lin3e369_relay lin3e525_young.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition pairsO (o:bool) Q := 18-2*origin o+4*Q.
Definition indexO (o:bool) Q := 20-3*origin o+8*Q.
Definition countO (o:bool) Q := 3-origin o+2*Q.
Definition first_dateO (o:bool) ka := (2*origin o+(ka-12))/8.
Definition atDateO o ka Q := balanceAt ka (indexO o Q) (countO o Q).
Definition roomAtO o n Q :=
 2*pairsO o (S Q)<=cntA (S n) o /\
 margin (level n) (indexO o Q+8*2) (countO o Q+2*2).
Definition matureO o n Fb Q r c :=
 RelayAt n o (pairsO o Q) (indexO o Q) (countO o Q) (Lres (S n) Fb) r c.
Definition freeAtO o n Fb R Q z c :=
 let ka:=level n in let r:=denZ (upperP ka) z R in
 if Q <? first_dateO o ka then young n Fb (indexO o Q) (countO o Q) r c
 else matureO o n Fb Q r c.
Definition freeAt := freeAtO false.
Lemma index_regular Q : indexO false Q=20+8*Q. Proof. reflexivity. Qed.
Lemma count_regular Q : countO false Q=3+2*Q. Proof. reflexivity. Qed.
Lemma index_line o Q : relayIndex o (pairsO o Q) (indexO o Q).
Proof. unfold relayIndex,firstIndex,pairsO,indexO. destruct o;cbn [origin];lia. Qed.
Lemma on_line o Q : indexO o Q=8+origin o+4*countO o Q.
Proof. unfold indexO,countO. destruct o;cbn [origin];lia. Qed.
Lemma next_date o Q :
 pairsO o (S Q)=fourMore (pairsO o Q) /\ indexO o (S Q)=nextEight (indexO o Q) /\
 countO o (S Q)=twoExtra (countO o Q).
Proof. unfold pairsO,indexO,countO,fourMore,nextEight,twoExtra. destruct o;cbn [origin];lia. Qed.
Lemma correct_dateO o ka Q : first_dateO o ka<=Q <-> ka+2*origin o<=19+8*Q \/ ka<=12 /\ 2*origin o<8*S Q.
Proof.
 unfold first_dateO. pose proof (Nat.div_mod (2*origin o+(ka-12)) 8 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (2*origin o+(ka-12)) 8 ltac:(lia)). destruct o;cbn [origin] in *;lia.
Qed.
Lemma current_rangeO o ka Q : first_dateO o ka<=Q -> largeExp ka (indexO o Q) (countO o Q).
Proof. rewrite correct_dateO. unfold largeExp,indexO,countO. destruct o;cbn [origin];lia. Qed.
Lemma free_mature o n Fb R Q z c : first_dateO o (level n)<=Q ->
 freeAtO o n Fb R Q z c=matureO o n Fb Q (denZ (upperP (level n)) z R) c.
Proof. intro H. unfold freeAtO. rewrite (proj2 (Nat.ltb_ge _ _) H). reflexivity. Qed.
End lin3h05_origin.

Module lin3h15_base.
Import lin3e9_inv lin3e38_k2 lin3e227_relay lin3e224_class lin3e495_class lin3e259_block lin3e368_origin lin3e374_dates lin3h05_origin.
Local Open Scope nat_scope.
Class Line := irr : bool.
Section Line.
Context {L : Line}.
Definition lineOg : nat := origin irr.
Lemma origin_range : lineOg<=1 /\ origin irr=lineOg.
Proof. unfold lineOg,origin. destruct irr; split; (lia||reflexivity). Qed.
End Line.
Section Pair.
Context {L : Line}.
Lemma dated_indices Q :
 indexB irr 2 Q=12+8*S Q-3*lineOg /\ waitB irr 2 Q=1+2*S Q-lineOg.
Proof. unfold lineOg,indexB,waitB,origin,indexAt,waitingAt,pairsAt. destruct irr; lia. Qed.
End Pair.
Section Class.
Context {L : Line}.
Definition first_date ka := first_dateO irr ka.
Lemma correct_date ka Q : first_date ka<=Q <-> ka+2*lineOg<=19+8*Q \/ ka<=12 /\ 2*lineOg<8*S Q.
Proof. apply correct_dateO. Qed.
Theorem class_date ka Q : 4<=ka ->
 ((remB ka irr 2 Q mod mZ (ka+5)=c2K ka)%Z <-> first_date ka<=Q).
Proof.
 intro K. unfold remB,balanceAt. rewrite upper_class_exact.
 - rewrite correct_date. unfold largeExp. rewrite (proj1 (dated_indices Q)),(proj2 (dated_indices Q)).
   pose proof origin_range. lia.
 - lia.
 - unfold shift_exp. rewrite (proj1 (dated_indices Q)),(proj2 (dated_indices Q)). pose proof origin_range. lia.
Qed.
End Class.
Section Mature.
Context {L : Line}.
Definition matureLine ka := irr=false \/ ka<=17.
Lemma mature_first ka : matureLine ka -> ka<20 -> first_date ka=0.
Proof.
 unfold matureLine,first_date,first_dateO,origin. intros M K. apply Nat.div_small.
 destruct irr;[destruct M as [M|M];[discriminate|lia]|lia].
Qed.
End Mature.
End lin3h15_base.

Module lin3e499_align.
Import lin3e92_inv lin3e227_relay lin3e228_capacity lin3e38_k2 lin3e27_geo lin3e497_norm.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem row_value ka i t :
 4<=ka -> expOK i (2+t) ->
 balanceAt ka (i+8) (S (S t))=(lam2*balanceAt ka i t+kap2K ka)%Z.
Proof.
 intros K E. unfold balanceAt. rewrite (shift_direct ka i t ltac:(lia) E). apply affine_next.
Qed.
End lin3e499_align.

Module lin3h16_e511_scale.
Import lin3e27_geo lin3e508_dist lin3e508_size lin3e510_size lin3e93_sweep lin3h15_base.
Local Open Scope Z_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation origin_range := (@lin3h15_base.origin_range LINE_).
Definition spanT d := (20-2*lineOg+8*d)%nat.
Definition weight d j := 273537564925*muL lam2^Z.of_nat j * factorY (10-lineOg+4*d) (5-lineOg+2*d).
Definition baseA d j := 640+87*weight d j.
Definition baseB d j := 3200+30*weight d j.
Lemma weight_bound d j : (j<=S d)%nat ->
 1<=weight d j /\ 65536*weight d j<=p4 (widthR (spanT d)).
Proof.
 pose proof origin_range as OR_.
 intro J. destruct (factor_size (10-lineOg+4*d) (5-lineOg+2*d) ltac:(lia)) as (L & U).
 assert (P:1<=muL lam2^Z.of_nat j<=p4 (19*j)).
 { split.
   - pose proof (Z.pow_pos_nonneg (muL lam2) (Z.of_nat j) ltac:(unfold muL,lam2;lia) ltac:(lia)). lia.
   - rewrite p4_eq,Nat2Z.inj_mul,Z.pow_mul_r by lia.
     apply Z.pow_le_mono_l;unfold muL,lam2;lia. }
 unfold weight. split;[nia|].
 apply Z.le_trans with (p4 (19+19*j+(8*(10-lineOg+4*d)+12))).
 - rewrite (quad_plus (19+19*j)),(quad_plus 19). change (p4 19) with 274877906944.
   pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (19*j)) (Z.lt_le_incl _ _ (quad_pos _)) U).
   nia.
 - apply quad_le. unfold spanT,widthR. lia.
Qed.
Lemma weight_shape d j : (15|weight d j) /\ (p4 (spanT d)|weight d j).
Proof.
 unfold weight,factorY. split.
 - exists (54707512985*muL lam2^Z.of_nat j*(493*1021^Z.of_nat (5-lineOg+2*d-2)*p4 (2*(10-lineOg+4*d)+5))). ring.
 - replace (2*(10-lineOg+4*d)+5)%nat with (5+spanT d)%nat by (unfold spanT;lia).
   rewrite (quad_plus 5). exists (273537564925*muL lam2^Z.of_nat j*(1479*1021^Z.of_nat (5-lineOg+2*d-2)*p4 5)). ring.
Qed.
End Line.
End lin3h16_e511_scale.

Module lin3h15_e504_ok.
Import Znumtheory lin3h15_base.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Definition clean ka := 2*first_date ka.
End Line.
End lin3h15_e504_ok.

Module lin3e496_place.
Import lin3e35_cst lin3r_rules lin3k_phi lin3e35_kap lin3e212_merge lin3e83_law lin3e494_front lin3e486_front lin3e494_place lin3e496_extra lin3e223_lower
 lin3e223_place lin3e223_token lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem place_token ka a t X y l r :
 4<=ka -> 2*(2+t)+5<=a+2<=12*ka -> 2+t<=9 ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 let i:=a+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 (3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t))%Z /\
 upperWalk ka (two_in ka a l) (stripe ka a t) X y r -[tm]->+
 placed ka i (S t) l w (nextRear ka y r).
Proof.
 intros H I J A i w.
 destruct (place_after ka a t X l (nextRear ka y r) H I ltac:(lia) A) as (X0 & W & V & P).
 split;[exact W|]. split;[exact V|]. refine (progress_trans _ _ _ _ _ P).
 pose proof (extra_wipe ka a t l (N.of_nat (6*Lp (upperP ka))) (trainS (upperP ka) (N.of_nat y) r) X H I ltac:(lia)) as Run.
 rewrite Nat2N.id in Run.
 replace (N.of_nat (6*Lp (upperP ka))+2)%N with (N.of_nat (6*Lp (upperP ka)+2)) in Run by lia. exact Run.
Qed.
End lin3e496_place.

Module lin3e496_relay.
Import lin3r_rules lin3e20_zone lin3e213_pair lin3e92_inv lin3e220_merge lin3e494_front lin3e486_front lin3e222_guard lin3e222_child lin3e222_pair lin3e38_cyc
 lin3e223_lower lin3e223_place lin3e223_token lin3e223_return lin3e223_eight lin3e492_band lin3e496_place lin3e494_cycle lin3e224_rear lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition four_pairs ka i l :=
 let j:=i+8 in two_in ka (i+6) (two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
Theorem through_relay ka i t s m g l r z :
 4<=ka -> 2*(2+t)+5<=i -> i+14<=12*ka -> 2+t+4<=9 ->
 carryData ka i t s m ->
 upperP ka+5<=z -> (p4 z<=2*Z.of_nat (afterChild ka g))%Z ->
 let j:=i+8 in let d:=S (S t) in let w:=produced ka j d in
 let y:=upperRemainder ka s g in let R:=nextRear ka y r in let f:=newGap ka j d s m in
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y=Z.of_nat (afterChild ka g)-upperCost (upperP ka) s)%Z /\
 (4100<=w /\ Z.of_nat w=cycleGap ka j (2+d)) /\
 (ccUK ka<=Z.of_nat f /\ p4 (upperP ka)<=2*Z.of_nat (afterChild ka f))%Z /\
 exists rho b, paidM ka (j+6) (S (S (2+d))) rho b /\
 ascent ka (four_pairs ka i l) (stripe ka (i+6) d) s m g r -[tm]->+
 mergedM ka l (stripe ka (j+6) (S (S d))) w (olderGap ka f R) rho b.
Proof.
 intros H I J B C D Paid j d w y R f. assert (K:3<=ka) by lia.
 pose proof (placed_gap ka i t H ltac:(lia) ltac:(lia)) as E.
 pose proof (proj2 (cycle_bounds ka i (2+t) _ H ltac:(lia)
    ltac:(unfold expOK;lia) ltac:(lia) E)) as U.
 pose proof (proj1 (upper_from_bound _ _ _ _ _ _ K U C)) as T.
 destruct (place_upper ka (four_pairs ka i l) (stripe ka (i+6) d) s m g r z
    K (proj1 C) D Paid) as (A & P & Q).
 fold (upperRemainder ka s g) in A,P,Q. fold y in A,P,Q.
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (place_token ka (i+6) d (bigToken s m) y L r H
    ltac:(unfold d;lia) ltac:(unfold d;lia) T) as (G & _ & Place).
 replace (i+6+2) with j in G,Place by (unfold j;lia).
 assert (F:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (early_cycle ka j d (upperReturn ka j d s m) l R (upperP ka)
   H ltac:(unfold j,d;lia) ltac:(unfold j;lia) ltac:(unfold d;lia) F G)
    as (X & Y & rho & b & Cost & Go).
 split;[exact (conj A P)|]. split;[exact X|]. split;[exact Y|].
 exists rho,b. split;[exact Cost|].
 eapply progress_trans;[exact Q|]. eapply progress_trans;[exact Place|exact Go].
Qed.
End lin3e496_relay.

Module lin3e506_wipe.
Import lin3e35_cst lin3r_rules lin3r_round lin3w_episodes lin3e35_kap lin3e83_law lin3e9_inv lin3e223_place lin3e223_token lin3e212_merge lin3e486_front
 lin3e494_front lin3e494_place lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem place_under ka a t X l r Ke W0 r0 :
 4<=ka -> 2*(2+t)+5<=a+2<=12*ka -> 3*(2+t)<=a+2 ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z -> Forall (le 2) Ke -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0=[S0]^^(N.to_nat (X-2)) *> r ->
 let i:=a+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 (3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t))%Z /\
 lin3w_wipe.CHr (two_in ka a l) (Ke++btoks (stripe ka a t)) W0 r0 -[tm]->+
 placed ka i (S t) l w r.
Proof.
 intros H I J A Hk Hw Hr i w.
 destruct (place_after ka a t X l r H I ltac:(lia) A) as (_ & W & V & P).
 split;[exact W|]. split;[exact V|].
 pose proof (stripe_run ka a t l (X-2)%N r Ke W0 r0 [] H ltac:(lia) Hk Hw Hr (Forall_nil _)) as Run. rewrite app_nil_r in Run.
 exact (progress_trans _ _ _ _ Run P).
Qed.
End lin3e506_wipe.

Module lin3e511_scale.
Local Open Scope nat_scope.
Notation spanT := (@lin3h16_e511_scale.spanT false).
Notation weight := (@lin3h16_e511_scale.weight false).
Notation weight_bound := (@lin3h16_e511_scale.weight_bound false).
Notation weight_shape := (@lin3h16_e511_scale.weight_shape false).
End lin3e511_scale.

Module lin3h10_route.
Import Individual62 lin3e227_relay.
Local Open Scope nat_scope.
Notation lineT ka J := (balanceAt ka (17+8*J) (2+2*J)) (only parsing).
End lin3h10_route.
