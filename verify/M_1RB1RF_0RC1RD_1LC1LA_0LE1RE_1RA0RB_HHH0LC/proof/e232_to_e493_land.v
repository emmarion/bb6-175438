(* 47 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String Znumtheory.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi e105_to_e707_train e106_to_e194_cut
 e111_to_e612_bound e115_to_e362_gate e116_to_e208_marker e12_to_e17_bval e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e197_bounds_to_dash
 e197_to_e213_contact e19_to_e21_chk e208_to_e371_end e210_to_e221_start e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry
 e224_to_e483_uniform e227_to_e335_child e229_to_e233_mark e229_to_e549_four e261_to_e355_merge e267_to_e581_range e26_to_e485_digits e27_to_e28_merge
 e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e331_pack_to_pack e33_to_e115_p10 e36_to_e78_old e38_to_e579_speed e39_to_e365_tight e39_to_e523_paid
 e39_to_w08_pow e482_to_e492_rem e485_to_e486_res e487_to_e493_test e493_head_to_word e51_to_e111_item e51_to_e93_frz e74_to_e196_spill e77_to_perf_ta
 e78_to_e79_pop e82_to_e456_cap e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e92_to_e509_factor e93_to_e612_life e94_to_e109_gh m1_to_m2_reent.
From L3 Require lin3e123_data lin3e206_single lin3e233_train lin3e264_height lin3e493_digits.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e232_upper.
Import lin3e213_train lin3e20_zone lin3e216_room lin3e9_unit lin3e9_inv lin3e221_loop lin3e38_sz lin3e223_place lin3e224_cross lin3e38_fin
 lin3e225_short lin3e225_path lin3e226_train lin3e226_space lin3e42_fast lin3e227_upper lin3e39_sz lin3e230_cost lin3e230_tight lin3e230_fire
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma cap_z x z : 0<=z -> x<=z -> Z.of_N (Z.to_N x)<=z.
Proof.
 intros A B. destruct (Z_le_dec 0 x) as [H|H];[rewrite Z2N.id by exact H;exact B|].
 assert (Z.to_N x=0%N) by lia. rewrite H0. exact A.
Qed.
Lemma frozen_upper ka y a b : (3<=ka)%nat ->
 4*a<=4^Z.of_nat (upperP ka) -> 0<=b ->
 let P:=upperP ka in
 thirdGap P (frozen P y a b)<=Z.of_nat y+32*p4 P.
Proof.
 intros K B C P. fold P in B.
 pose proof (regA_PL ka 1 K) as H. change (RegA P) in H.
 destruct (cost_child _ H) as (_ & V & _). destruct H as (R & S0a & _).
 pose proof (lvk2_K ka K) as F. fold (upperP ka) in F. fold P in F.
 destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & D & _).
 fold (tollL P) in O,D.
 pose proof (A_big _ R) as U. pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (OGPE_R _ R) as E.
 pose proof (psiE0_R _ R S0a) as T.
 assert (G: Z.of_N (Z.to_N (gz (N.of_nat (y-2))+4*a-KR P-tollL P))<=Z.of_nat y+4^Z.of_nat P).
 { apply cap_z;unfold gz;lia. }
 assert (J:0<=128*4^Z.of_nat P*b) by (apply Z.mul_nonneg_nonneg;lia).
 rewrite p4_eq. unfold thirdGap.
 assert (M:Z.of_N (frozen P y a b)<=Z.of_nat y+32*4^Z.of_nat P).
 { unfold frozen. apply cap_z;lia. }
 lia.
Qed.
Lemma separate n :
 let e:=exitSize n in let ka:=level n in
 2*(16*p4 e+32*p4 (upperP ka))<p4 (third ka).
Proof.
 intros e ka.
 assert (J:(S (S (S e))<=third ka)%nat).
 { pose proof (far_scales n). unfold e,exitSize,trainExit,childP,third,qHigh,ka in *.
   unfold upperP,Pnx in *. lia. }
 assert (R:(S (S (upperP ka))<=e)%nat) by (unfold e,exitSize,trainExit,qHigh,ka;lia).
 pose proof (compare_p4 _ _ J) as L. pose proof (compare_p4 _ _ R) as M.
 rewrite !fourS in L. rewrite !fourS in M. pose proof (four_pos (upperP ka)). lia.
Qed.
End lin3e232_upper.

Module lin3e232_psi.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e38_lvk lin3e20_zone lin3e16_child lin3e27_law lin3e38_sz lin3e223_place lin3e224_cross lin3e229_hit
 lin3e230_cross lin3e230_fire lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma psi_lower P a :
 (3<=P)%nat ->
 2*(a+(4*Z.of_nat (2*S P+2)+8))<=5*p4 (2*S P+2) ->
 15*p4 (S (Pnx P))<=2*(CD P-30*FF (2*P+3)*a).
Proof.
 intros H B. unfold CD,FF.
 rewrite !p4_eq in *.
 set (q:=(2*S P+2)%nat) in *.
 replace (2*P+3+2)%nat with (S q) by (unfold q;lia).
 replace (S (Pnx P)) with (S (q+q)) by (unfold q,Pnx;lia).
 rewrite !Nat2Z.inj_succ,Nat2Z.inj_add,!Z.pow_succ_r,Z.pow_add_r by lia.
 pose proof (lin3e38_lvk.p4_lin q ltac:(unfold q;lia)).
 assert (Z.of_nat (2*P+3)+1=Z.of_nat q) by (unfold q;lia).
 assert (Q:5<=Z.of_nat q) by (unfold q;lia).
 set (x:=4^Z.of_nat q) in *.
 assert (L:2*a<=5*x) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) L).
 nia.
Qed.
Lemma fired_large ka x g rho m s inc :
 (3<=ka)%nat -> fired ka x g rho m s inc ->
 2*hitValue (upperP ka) x (Z.of_N g)<=5*4^Z.of_nat (qHigh ka) ->
 p4 (third ka)<=2*psi (FO (third ka) tE) s.
Proof.
 intros K (_ & _ & E & _) B.
 pose proof (regP2 ka K) as (H & _). fold (upperP ka) in H.
 pose proof (psi_lower (upperP ka) (heightU ka x-(Z.of_N g-4)) ltac:(lia)
    ltac:(rewrite p4_eq;exact B)) as L.
 rewrite <-E in L. fold (third ka) in L. lia.
Qed.
End lin3e232_psi.

Module lin3e233_end.
Import lin3e17_val lin3e82_word lin3e233_middle lin3e233_word lin3e233_mark lin3e233_train lin3e107_sweep lin3e51_sweepv lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition after3 q p I b : sst :=
 (KE,[],(3+z3 q p)%nat,-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b).
Theorem end3 q p I b : scales3 q p -> middle q I -> p4 p<=Z.of_nat b ->
 vobjX (firstOdd q I) (OA (dtsN (S (S p))) (N.of_nat b))=Some (after3 q p I b).
Proof.
 intros H M F.
 change (match vtrain (firstOdd q I) (dtsN (S (S p))) with
   | Some v=>vend v true (N.of_nat b) | None=>None end=Some (after3 q p I b)).
 rewrite (sweep3 q p I H M).
 destruct (train3_range q p I H M) as (R & A & B).
 destruct (end3_price _ _ H) as (E & D).
 set (z:=z3 q p) in *. set (J:=train3 p I) in *.
 set (L:=lval [0%nat] z J).
 assert (W:L=J+2) by (unfold L,lval;rewrite R;change (hv [0%nat]) with 0;lia).
 assert (X:0<=mdZ (Z.of_nat z)) by (unfold mdZ;nia).
 unfold firstOdd,vend,after3. cbv zeta. fold z J L. rewrite R.
 cbn [Nat.even]. change (Z.of_nat 0) with 0. change (Z.of_nat 2) with 2.
 replace (Z.of_N (N.of_nat b)) with (Z.of_nat b) by lia.
 repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end. reflexivity.
Qed.
End lin3e233_end.

Module lin3e233_pass.
Import lin3e17_val lin3e116_abs lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e107_cfold lin3e190_merge lin3e20_zone lin3e221_loop
 lin3e223_place lin3e224_cross lin3e225_short lin3e225_path lin3e226_train lin3e226_space lin3e230_fire lin3e233_middle lin3e232_odd lin3e233_word
 lin3e233_mark lin3e51_sweepv lin3e233_end lin3e227_start lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition span3 n := exitSize n-2.
Lemma train_scale n :
 exitSize n=S (S (span3 n)) /\ scales3 (third (level n)) (span3 n).
Proof.
 pose proof (far_scales n). pose proof (proj1 (exit_scale n)).
 unfold span3,exitSize,trainExit,scales3,third,childP,qHigh in *.
 unfold upperP,Pnx in *. lia.
Qed.
Definition lastObj p b := OA (dtsN (S (S p))) (N.of_nat b).
Lemma tail3 n b r : tailAt n b r=objsV [lastObj (span3 n) b] r.
Proof.
 unfold tailAt,lin3e197_span.behind,lastObj. rewrite (proj1 (train_scale n)).
 replace (S (S (span3 n))-1) with (S (span3 n)) by lia.
 rewrite dts_train by lia.
 cbn [objsV]. rewrite (dtsN_S (S (span3 n))). cbn [map trainR].
 rewrite lin3e0_fastphi.LpF_eq,LpN_eq,Nat2N.id.
 replace (N.to_nat (6*N.of_nat (Lp (S (span3 n))))) with (6*Lp (S (span3 n))) by lia.
 reflexivity.
Qed.
Definition afterTrain q p I l b r c :=
 exists W G j, Rep (after3 q p I b) W G /\
 c=cfgS (after3 q p I b) W l j ([S0]^^(N.to_nat G) *> r).
End lin3e233_pass.

Module lin3e234_scale.
Import lin3e17_any lin3e136_gap lin3e213_contact lin3e213_train lin3e35_kap lin3e20_zone lin3e201_apply lin3e218_return lin3e219_path lin3e221_loop
 lin3e223_place lin3e224_cross lin3e197_dash lin3e225_path lin3e226_train lin3e226_descent lin3e226_space lin3e233_pass lin3e233_train lin3e230_fire
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition even3 n := 3+z3 (third (level n)) (span3 n).
Lemma later_scale n :
 exitSize n<=even3 n /\ even3 n<=6*depth n+19.
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _).
 unfold lin3e197_dash.wide in E.
 unfold even3,z3,span3,exitSize,trainExit,third,qHigh,childP.
 rewrite depth_formula. unfold upperP,Pnx,PK,level. lia.
Qed.
Lemma cheap_exit n D W :
 let q:=qHigh (level n) in let p:=childP n in let E:=trainResult q p (value q D) in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 length W=S q -> (Ew W=4*value q D+4)%Z ->
 (exitCost (exitSize n) E<=16*p4 (exitSize n))%Z.
Proof.
 intros q p E R L V.
 destruct (parent_train _ _ _ _ (parent_range n D R) L V) as (X & k & A & B & _).
 pose proof (Ew_ub X) as U. rewrite A,B,<-p4_eq,fourS in U. fold (exitSize n) E in U.
 pose proof (p4_Lp (exitSize n-1)) as H.
 replace (S (exitSize n-1)) with (exitSize n) in H by (unfold exitSize,trainExit;lia).
 pose proof (four_pos (exitSize n)). unfold exitCost. rewrite fourS. change (E<=4*p4 (exitSize n)-4)%Z in U. lia.
Qed.
End lin3e234_scale.

Module lin3e236_deposit.
Import lin3r13_psi lin3e213_train lin3e20_zone lin3e214_end lin3e216_room lin3e221_loop lin3e223_place lin3e224_cross lin3e38_fin lin3e226_space
 lin3e42_fast lin3e229_hit lin3e230_fire lin3e234_scale lin3e233_pass lin3e233_train lin3e232_upper lin3e227_room lin3e34_tr lin3e232_psi
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition deposit s m inc := bigToken s (inc+m)%N.
Definition front3 ka:=Pnx (upperP ka).
Definition depositSize n:=S (S (z3 (third (level n)) (span3 n))).
Lemma deposit_scale n :
 front3 (level n)+5<=depositSize n /\ exitSize n<=depositSize n /\
 even3 n=S (depositSize n).
Proof.
 destruct (train_scale n) as (A & H & Q). unfold depositSize,front3,even3,z3.
 unfold third in *. lia.
Qed.
Lemma deposit_price n y :
 (p4 (even3 n)<=4*Z.of_N (y-2))%Z ->
 (p4 (depositSize n)<=Z.of_nat (N.to_nat y))%Z.
Proof. rewrite (proj2 (proj2 (deposit_scale n))),fourS. lia. Qed.
Lemma deposit_room n x g rho m s inc :
 let ka:=level n in let a:=deposit s m inc in
 fired ka x g rho m s inc ->
 (2*hitValue (upperP ka) x (Z.of_N g)<=5*4^Z.of_nat (qHigh ka))%Z ->
 (p4 (third ka)<=2*Z.of_N (a-2))%Z /\
 (p4 (exitSize n)<=Z.of_nat (N.to_nat a))%Z /\
 (B0of (upperP ka) (M2K ka)<=Z.of_N (a-2))%Z.
Proof.
 intros ka a H B. assert (K:3<=ka) by (unfold ka,level;lia).
 pose proof (fired_large _ _ _ _ _ _ _ K H B) as D.
 assert (U:(p4 (third ka)<=2*Z.of_N (a-2))%Z) by
   (unfold psi in D; unfold a,deposit,bigToken;lia).
 split;[exact U|]. split.
 - pose proof (separate n) as Y. cbv zeta in Y. fold ka in Y.
   pose proof (four_pos (upperP ka)). pose proof (four_pos (exitSize n)). lia.
 - set (P:=upperP ka) in *.
   apply large_B0.
   + exact (regA_PL ka 1 K).
   + pose proof (lvk2_K _ K) as F. fold (upperP ka) in F. fold P in F.
     destruct F as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A & C & _). lia.
   + pose proof (compare_p4 (S (S (S (S (S (S (P+P))))))) (third ka)
       ltac:(unfold third,Pnx;fold P;lia)) as A.
     rewrite !fourS,p4plus in A. lia.
Qed.
End lin3e236_deposit.

Module lin3e236_measure.
Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi lin3b2_rle lin3e20_zone lin3e20_asc lin3e9_unit lin3e9_inv lin3e20_carry
 lin3e222_child lin3e221_loop lin3e223_place lin3e223_eight lin3e224_cross lin3e38_fin lin3e224_rear lin3e34_tr lin3e227_relay lin3e227_upper
 lin3e228_loop lin3e229_hit lin3e229_facts lin3e229_test lin3e230_cost lin3e230_tight lin3e28_cert lin3e28_carry lin3e17_valb lin3e230_cross
 lin3e230_enter lin3e230_fire lin3e230_loop.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition measured ka x g rho m s inc :=
 fired ka x g rho m s inc /\ psi (FE (qHigh ka) tE) rho=heightU ka x.
Theorem fire_measured ka k d rs g gf s n G y :
 let st:lst:=(rs,bigSix ka,Some g,Some gf) in let P:=upperP ka in
 (3<=ka)%nat -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=d ->
 UpPre ka d st -> fits ka d st -> passesU ka k d st -> funded ka y st ->
 exists Bs rho m s2 inc,
 labelsU ka d rs s n Bs /\ ge2 Bs /\
 measured ka (highLast ka d st) g rho m s2 inc /\
 Z.of_nat y<=2*thirdGap P gf /\
 forall l Rt, upAt P l s n G (denZ P (zone ka st) Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) s2 (inc+m)%N (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros st P K T E H A (Y0 & Y5 & W) (D & U & B).
 destruct (cross_trail ka d rs g gf s n G K T E H A)
   as (Bs & a & b & rho & m & X & M & Z0 & O & J).
 destruct H as ([_ [_ Hg]] & _).
 destruct (mergeB_ok (S P) a b _ _ _ rho m 4100 0inf 0inf M ltac:(clear;lia)) as (_ & I & _).
 set (c:=(2*P+3)%nat). set (q:=third ka).
 assert (Q:qHigh ka=S c) by (unfold qHigh,c,P;lia).
 assert (Q':(2*c+3)%nat=q) by (unfold q,third,c,P,Pnx;lia).
 assert (G4:Z.of_N (g-4)=Z.of_N g-4) by (clear - Hg;lia).
 set (x:=highLast ka d st).
 assert (C:certC c rho (g-4) (ka+5) (ka+6) k=true).
 { apply (certC_intro c (qHigh ka) rho (g-4) (hitValue P x (Z.of_N g)) _ _ _
     Q ltac:(unfold c;lia) I ltac:(clear - Hg;lia));[|exact Y0|exact Y5|exact W].
   rewrite J,G4. reflexivity. }
 destruct (certC_dec _ _ _ _ _ _ D C) as (ct & s2 & inc & HC & T2).
 fold P c in HC,T2. rewrite Q' in HC,T2.
 destruct (e20_carry_value _ _ _ _ _ _ _ _ _ HC T2) as (V & L).
 rewrite <- Q,J,G4 in V. rewrite G4 in L.
 exists Bs,rho,m,s2,inc. split;[exact Z0|]. split;[exact (proj1 X)|]. split.
 - split;[|exact J]. split;[exact T2|]. split;[exact O|]. split.
   + change (Z.of_nat 4) with 4 in V. rewrite Z.sub_diag,Z.mul_0_r,Z.sub_0_r in V. exact V.
   + change (Z.of_nat 4) with 4 in L. refine (eq_trans L _). unfold c,P. ring.
 - split;[exact B|]. rewrite Q in M.
   exact (enter_child P s n G _ g gf Bs a b _ rho m ct s2 inc
      ltac:(pose proof (proj1 (lvk2_K ka K));unfold P,upperP;lia)
      X M Hg HC ltac:(unfold thirdGap in B |- *;fold P in B;clear - B;lia) U).
Qed.
Local Open Scope nat_scope.
Definition MeasuredAt ka N k i t l Rt st y dst :=
 let P:=upperP ka in let d:=balanceAt ka i t in
 exists rs g gf u x Bs rho m s2 inc,
 st=(rs,bigSix ka,Some g,Some gf) /\
 carryData ka (nextEight i) (twoExtra t) u x /\
 labelsU ka d rs u x Bs /\ ge2 Bs /\ measured ka (highLast ka d st) g rho m s2 inc /\
 (Z.of_nat y<=2*thirdGap P gf)%Z /\
 dst=upAt (Pnx P) (ls (relayLeft ka N k i t l) (btoks Bs)) s2 (inc+m)%N
   (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Theorem measured_loop n N k i t l Rt st c y w :
 let ka:=level n in let d:=balanceAt ka i t in
 Loop n N k i t l Rt st c -> fits ka d st -> passesU ka w d st -> funded ka y st ->
 exists dst, c -[tm]->+ dst /\ MeasuredAt ka N k i t l Rt st y dst.
Proof.
 intros ka d (P & _ & _ & _ & G & A & s & m & u & x & B & C & ->) F W Y.
 assert (K:3<=ka) by (unfold ka,level;lia).
 destruct st as [[[rs L] [g|]] [gf|]];try contradiction.
 assert (EL:L=bigSix ka) by exact (proj1 (proj2 (proj1 P))). subst L.
 pose proof (relay_guard _ _ _ _ _ _ _ K G A B C) as D.
 pose proof (proj1 C) as T. rewrite upperSize in D,T.
 set (gap:=newGap ka (nextEight i) (twoExtra t) s m).
 set (R:=N.of_nat (afterChild ka gap)).
 assert (E:(Z.of_N R-Z.of_N (bOf (S (upperP ka)) u)=d)%Z).
 { unfold R,gap,d. fold ka in D. lia. }
 destruct (fire_measured ka w d rs g gf u x R y K T E P F W Y)
   as (Bs & rho & v & s2 & inc & Z0 & H & J & L0 & Run).
 specialize (Run (relayLeft ka N k i t l) Rt).
 unfold upAt at 1 in Run. unfold R in Run. rewrite Nat2N.id in Run.
 unfold ascent. rewrite upperSize. rewrite lin3d31_orbit.phiO_N in Run.
 eexists. split;[exact Run|].
 exists rs,g,gf,u,x. exists Bs,rho,v,s2,inc.
 exact (conj eq_refl (conj C (conj Z0 (conj H (conj J (conj L0 eq_refl)))))).
Qed.
End lin3e236_measure.

Module lin3e237_value.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e16_child lin3e16_turn lin3e20_zone lin3e27_merge lin3e27_law lin3e223_place lin3e224_cross
 lin3e230_cross lin3e230_fire lin3e236_measure lin3e236_deposit.
Local Open Scope Z_scope.
Definition pc3 (P:nat):=(2*P+3)%nat.
Definition odd3 P := (2*pc3 P+3)%nat.
Definition phi3 P s := psi (FO (odd3 P) tE) s.
Definition final3 P := Z.of_nat (lin3s3_fdesc.usedEndF (odd3 P) t1)+Z.of_nat (cQ (odd3 P)).
Definition price3 P x g :=
 CD P-30*FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4)).
Definition yield3 P x g :=
 price3 P x g+
 15*((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true-3-
     (128*4^Z.of_nat P*x+PEc (S P) (KR P) true)+(Z.of_N g-4))+
 5*(2*FF (pc3 P)+12*Z.of_nat (pc3 P)+55).
Lemma measured_data ka x g rho m s inc :
 let P:=upperP ka in
 measured ka x g rho m s inc ->
 15*(Z.of_N (deposit s m inc)-6)=yield3 P x g /\
 15*Z.of_N (bOf (third ka) s)=price3 P x g-15*phi3 P 0+15*final3 P.
Proof.
 intros P ((S0a & O & J & T) & E).
 assert (H:qHigh ka=S (pc3 P)) by (unfold qHigh,pc3,P;lia).
 assert (Q:odd3 P=third ka) by (unfold odd3,pc3,third,Pnx,P;lia).
 rewrite H,psiE_cells in E.
 fold P in O,J,T. fold (pc3 P) in J,T. change (15*psi (FO (third ka) tE) s=price3 P x g) in J.
 split.
 - rewrite psiO_cells in J. unfold yield3,deposit,bigToken.
   unfold heightU in E. fold P in E. lia.
 - unfold phi3,final3. rewrite Q,(bOf_psi _ _ S0a). lia.
Qed.
End lin3e237_value.

Module lin3e257_div.
Import lin3e9_unit lin3e27_merge lin3e237_value lin3e27_law lin3e16_child.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma fourth_power n : exists a, 4^(2*Z.of_nat n)=15*a+1.
Proof.
 induction n as [|n [a E]].
 - exists 0. reflexivity.
 - exists (16*a+1). rewrite Nat2Z.inj_succ.
   replace (2*Z.succ (Z.of_nat n)) with (2*Z.of_nat n+2) by lia.
   rewrite Z.pow_add_r,E by lia. ring.
Qed.
Lemma ff_residue P : exists a, FF (pc3 P)=15*a+4.
Proof.
 destruct (fourth_power (P+2)%nat) as [a E]. exists (4*a).
 unfold FF,pc3. replace (Z.of_nat (2*P+3+2)) with (2*Z.of_nat (P+2)+1) by lia.
 rewrite Z.pow_add_r,E by lia. ring.
Qed.
Lemma divisors P : exists b c,
 CD P=15*b /\ 5*(2*FF (pc3 P)+12*Z.of_nat (pc3 P)+55)=15*c.
Proof.
 destruct (ff_residue P) as [a H].
 unfold CD. change (2*P+3)%nat with (pc3 P). rewrite H.
 exists (330*a*a+176*a+15-8*(Z.of_nat (pc3 P)+3)*(15*a+5)).
 exists (10*a+4*Z.of_nat (pc3 P)+21). split;ring.
Qed.
Definition bill P x g := price3 P x g-15*phi3 P 0+15*final3 P.
Definition token P x g := 6+yield3 P x g/15.
Theorem exact_fees P x g :
 15*(token P x g-6)=yield3 P x g /\ 15*(bill P x g/15)=bill P x g.
Proof.
 destruct (divisors P) as (b & c & H & G).
 unfold token,bill,yield3,price3. rewrite H,G.
 replace (30*FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4)))
    with (30*(FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4)))) by ring.
 clear H G. generalize (FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4))),
    ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true-3-
     (128*4^Z.of_nat P*x+PEc (S P) (KR P) true)+(Z.of_N g-4)),(phi3 P 0),(final3 P).
 intros. split;lia.
Qed.
End lin3e257_div.

Module lin3e257_gate.
Import lin3e41_tow lin3e229_last lin3e39_link lin3e27_geo lin3e8_arith lin3e34_tr lin3e38_up lin3e257_exit lin3e28_cert lin3e257_div lin3e229_hit
 lin3e230_cost.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition lands d u g :=
 let P:=dP d in let x:=hitValue P u (Z.of_N g) in let E:=(2*S P+2)%nat in
 0<=x /\ 2*x<=5*4^Z.of_nat E /\
 winC E (dkc d) (djc d) (dkk d) (Z.to_N x mod 4^N.of_nat (S (djc d)))=true.
Definition enough d u g gf :=
 let P:=dP d in
 lands d u g /\ 0<=thirdGap P gf /\
 2<=token P u g /\ B0of P (dM d)<=token P u g-2.
Definition scaleR d := scG (dlam d) (dkap d).
Definition outR d := exitR (dlam d) (dkap d).
Definition roomR d r n :=
 muL (dlam d)^Z.of_nat n * vL (dlam d) (dkap d) r <=
 dlam d^Z.of_nat n * vL (dlam d) (dkap d) (dM d).
Lemma scalar_room d s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) ->
 (roomR d r (length (rsOf s)) <-> outR d r (length (rsOf s)) <= dM d).
Proof.
 intros D (( _ & _ & G & _) & _) (_ & _ & H).
 change (GeoL (dlam d) (dkap d) (rsOf s)) in G.
 pose proof (proj1 (proj2 D)) as L.
 assert (B:match rsOf s with []=>True|x::_=>
     vL (dlam d) (dkap d) r=dlam d*vL (dlam d) (dkap d) x end).
 { destruct (rsOf s);[exact I|apply (vL_aff _ L);exact H]. }
 pose proof (proj1 (geoL_next _ _ 0 _ r G B)) as T.
 assert (E:length (trR 0 r (map (gOut 0) (rsOf s)))=S (length (rsOf s)))
   by (rewrite trR_length,map_length;reflexivity).
 assert (U:exists xs, trR 0 r (map (gOut 0) (rsOf s))=r::xs).
 { destruct (map _ _);eexists;reflexivity. }
 destruct U as [xs X]. rewrite X in T,E. injection E as E. rewrite <-E.
 unfold outR. rewrite <- (exit_value _ _ _ _ L T). unfold roomR.
 rewrite <- (geo_last _ _ _ _ T),<-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;lia).
 split;[apply (vL_mono _ L)|apply (vL_mono' _ L)].
Qed.
Local Opaque lin3e237_value.phi3 lin3e237_value.final3.
End lin3e257_gate.

Module lin3e257_budget.
Import lin3r_round lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e11_inv lin3e27_merge lin3e41_tow lin3e228_free lin3e255_tick
 lin3e41_cyc lin3e8_arith lin3e34_tr lin3e38_up lin3e227_upper lin3e257_exit lin3e257_div lin3e257_gate lin3e9_inv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fields := (nat*N*option N*option N)%type.
Definition brief (s:lst) : fields :=
 let '(rs,G,a,b):=s in (length rs,G,a,b).
Definition localNext d r (v:fields) : fields :=
 let '(n,G,a,b):=v in let P:=dP d in let x:=outR d r n in
 match a,b with
 | None,_ => (S n,(6*lin3e0_fastphi.LpF P)%N,
    Some (Z.to_N (gz G+4*x-KR P-tollL P)),b)
 | Some g,None =>
   let A:=128*4^Z.of_nat P in let q:=(2*S P+2)%nat in
   (n,Z.to_N ((A+1)*x+OGc (S P) (KR P) true),None,
      Some (Z.to_N (Z.of_N g-4-(A*x+PEc (S P) (KR P) true-psi (FE q tE) 0)
                -Z.of_nat (lin3m2_ahalf.cOv q))))
 | Some g,Some _ => (n,(Z.to_N (token P x g)-2)%N,None,None)
 end.
Definition localOK d r (v:fields) :=
 let '(n,G,a,b):=v in let x:=outR d r n in
 x<=dM d /\ match a,b with
 | Some g,Some gf=>enough d x g gf
 | _,_=>True end.
Definition betweenD d e :=
 LinkD (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d)
        (dh e) (dc e) (dlo e).
Definition initialD d e s z u :=
 betweenD d e s u /\ match rsOf z with []=>True|x::_=>u=scaleR e x end.
Definition slot d r (s:lst) :=
 let '(rs,G,a,b):=s in let P:=dP d in
 match a with
 | None=>plS P r rs G b
 | Some g=>mgS P r rs g
 end.
Lemma slot_tick d ds s t r :
 hasSpace s -> roomR d r (length (rsOf s)) ->
 tick (d::ds) r (s::t) (slot d r s::t).
Proof.
 intros H F. apply Z.leb_le in F.
 destruct s as [[[rs G] [g|]] [b|]];[contradiction|..].
 all: change (capSb (dlam d) (dkap d) (dM d) r rs=true) in F;
   unfold tick;cbn [upT];unfold upSd,upSP,upSF;rewrite F;reflexivity.
Qed.
Lemma slot_next d s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) -> hasSpace s ->
 brief (slot d r s)=localNext d r (brief s).
Proof.
 intros D I F H. pose proof (scalar_exit _ _ _ D I F) as E.
 destruct s as [[[rs G] [g|]] [b|]];[contradiction|..].
 all: change (last (newL (dP d) r rs) 0=outR d r (length rs)) in E;
   cbn [slot plS mgS brief localNext];rewrite E;unfold newL;
   rewrite ?removelast_length,trR_length,map_length;reflexivity.
Qed.
End lin3e257_budget.

Module lin3e257_forget.
Import lin3e257_gate lin3e257_budget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition input := (Z*fields)%type.
Definition moveR d (z:input) : input :=
 (scaleR d (fst z),localNext d (fst z) (snd z)).
Definition atR d j := Nat.iter j (moveR d).
Definition blankSlot (v:option N) := match v with Some _=>Some 0%N | None=>None end.
Definition shapeR (z:input) : input :=
 let '(r,(n,_,a,b)):=z in (r,(n,0%N,blankSlot a,blankSlot b)).
Local Opaque lin3e257_div.token lin3e9_unit.KR outR scaleR lin3e27_merge.OGc lin3e27_merge.PEc lin3e227_upper.tollL lin3r13_psi.psi.
Lemma forget_six d z : atR d 6 (shapeR z)=atR d 6 z.
Proof. destruct z as [r [[[n G] [g|]] [b|]]];reflexivity. Qed.
Definition phaseR (v:fields) :=
 match v with
 | (_,_,None,None)=>0 | (_,_,Some _,None)=>1
 | (_,_,None,Some _)=>2 | (_,_,Some _,Some _)=>3 end.
Definition markers (v:fields) := let '(n,_,_,_):=v in n.
Definition added a j := (j+(1-a mod 2))/2.
Definition stub n a : fields :=
 match a with
 | 0=>(n,0%N,None,None)
 | 1=>(n,0%N,Some 0%N,None)
 | 2=>(n,0%N,None,Some 0%N)
 | _=>(n,0%N,Some 0%N,Some 0%N)
 end.
Lemma markers_at d r v j :
 markers (snd (atR d j (r,v)))=markers v+added (phaseR v) j.
Proof.
 revert r v. induction j as [|j IH];intros r [[[n G] [g|]] [b|]].
 all:try (change (n=n+0);lia).
 all:unfold atR;rewrite Nat.iter_succ_r;fold (atR d j);unfold moveR at 1;
    rewrite IH;cbn [fst snd localNext phaseR markers].
 all: first [change (n+(j+1)/2=n+(S j+0)/2);rewrite Nat.add_0_r,Nat.add_1_r;reflexivity
            |change (S n+(j+0)/2=n+(S j+1)/2);rewrite Nat.add_0_r].
 all:replace (S j+1) with (j+1*2) by lia;rewrite Nat.div_add by lia;lia.
Qed.
Lemma phase_at d r v j :
 phaseR (snd (atR d j (r,v)))=(phaseR v+j) mod 4.
Proof.
 revert r v. induction j as [|j IH];intros r [[[n G] [g|]] [b|]].
 all:try reflexivity.
 all:unfold atR;rewrite Nat.iter_succ_r;fold (atR d j);unfold moveR at 1;
    rewrite IH;cbn [fst snd localNext phaseR].
 all:try (f_equal;lia).
 replace (3+S j) with (0+j+1*4) by lia. rewrite Nat.mod_add by lia. reflexivity.
Qed.
End lin3e257_forget.

Module lin3e257_peak.
Import lin3e41_tow lin3e27_geo lin3e257_exit lin3e257_gate lin3e257_budget lin3e39_link lin3e257_forget.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma increasing_exit l k r n m :
 2<=l -> 0<=vL l k r -> (m=n \/ m=S n) ->
 exitR l k r n<=exitR l k (scG l k r) m.
Proof.
 intros L V E. unfold exitR. rewrite vL_scG.
 apply Z.div_le_mono;[lia|]. apply Z.sub_le_mono_r.
 assert (Y:1<=muL l) by (unfold muL;lia).
 assert (P:0<=muL l^Z.of_nat n) by (apply Z.pow_nonneg;lia).
 destruct E as [-> | ->].
 - apply Z.div_le_mono;[apply Z.pow_pos_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_l;nia.
 - rewrite Nat2Z.inj_succ,!Z.pow_succ_r by lia.
   replace (muL l*muL l^Z.of_nat n*(l*vL l k r)) with
      (l*(muL l*(muL l^Z.of_nat n*vL l k r))) by ring.
   rewrite Z.div_mul_cancel_l by (try lia;apply Z.pow_nonzero;lia).
   apply Z.div_le_mono;[apply Z.pow_pos_nonneg;lia|].
   assert (0<=muL l^Z.of_nat n*vL l k r) by nia. nia.
Qed.
Definition sizeTest d (z:input) := outR d (fst z) (markers (snd z)).
Definition nonneg d (z:input) := 0<=vL (dlam d) (dkap d) (fst z).
Lemma rising d z : 2<=dlam d -> nonneg d z ->
 nonneg d (moveR d z) /\ sizeTest d z<=sizeTest d (moveR d z).
Proof.
 intros L H. split.
 - unfold nonneg,moveR,scaleR in *. cbn [fst]. rewrite vL_scG. nia.
 - unfold sizeTest. cbn [moveR fst snd]. apply increasing_exit;[exact L|exact H|].
   destruct z as [r [[[n G] [g|]] [gf|]]];cbn [snd localNext markers];auto.
Qed.
Lemma peak d z i j :
 2<=dlam d -> nonneg d z -> (i<=j)%nat ->
 sizeTest d (atR d i z)<=sizeTest d (atR d j z).
Proof.
 intros L H B.
 assert (N:forall a,nonneg d (atR d a z)).
 { intro a. induction a;[exact H|exact (proj1 (rising d _ L IHa))]. }
 induction B;[lia|].
 exact (Z.le_trans _ _ _ IHB (proj2 (rising d _ L (N m)))).
Qed.
End lin3e257_peak.

Module lin3e257_counts.
Import lin3e41_tow lin3e27_geo lin3e38_up lin3e257_gate lin3e257_budget lin3e39_link lin3e257_peak.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma input_nonneg d s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) -> nonneg d (r,brief s).
Proof.
 intros D ((_ & _ & _ & V) & _) (_ & _ & H).
 change (Forall (fun x=> (0<=vL (dlam d) (dkap d) x)%Z) (rsOf s)) in V.
 change (0<=vL (dlam d) (dkap d) r)%Z.
 destruct (rsOf s) as [|x xs];[exact H|].
 rewrite H. change (0<=vL (dlam d) (dkap d) (scG (dlam d) (dkap d) x))%Z.
 rewrite vL_scG. apply Z.mul_nonneg_nonneg;[pose proof (proj1 (proj2 D));lia|].
 exact (Forall_inv V).
Qed.
Lemma link_exists d e ds s z t :
 ChD d e -> TInv (d::e::ds) (s::z::t) -> exists u, initialD d e s z u.
Proof.
 intros (_ & L & K & _) (_ & (u & B & H) & _).
 exists u. split;[exact B|]. unfold scaleR,scG. rewrite L,K. exact H.
Qed.
End lin3e257_counts.

Module lin3e257_free.
Import lin3e41_tow lin3e228_free lin3e41_cyc lin3e38_up lin3e257_gate lin3e257_budget lin3e39_link.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma initial_first d e s z u :
 ChD d e -> initialD d e s z u -> Firstd e u (rsOf z).
Proof.
 intros (_ & L & K & _) (H & B).
 unfold Firstd. unfold scaleR,scG in B. rewrite L,K in B |- *.
 exact (linkD_first (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d)
   (dh e) (dc e) (dlo e) s u (rsOf z) H B).
Qed.
Lemma slot_initial d e s z r u :
 initialD d e s z u -> Firstd d r (rsOf s) -> roomR d r (length (rsOf s)) ->
 hasSpace s -> initialD d e (slot d r s) z u.
Proof.
 intros (H & U) F B S0a. split;[|exact U].
 destruct s as [[[rs G] [g|]] [b|]];[contradiction|..].
 - exact (linkD_merge _ _ _ _ _ _ _ _ _ _ rs G g u r H F B).
 - exact (linkD_place2 _ _ _ _ _ _ _ _ _ _ rs G b u r H F B).
 - exact (linkD_place0 _ _ _ _ _ _ _ _ _ _ rs G u r H F B).
Qed.
End lin3e257_free.

Module lin3e257_link.
Import lin3e9_unit lin3e41_tow lin3e255_tick lin3e41_cyc lin3e255_clock lin3e34_tr lin3e38_up lin3e257_div lin3e230_cost lin3e257_gate lin3e39_sz
 lin3e257_budget lin3e39_link.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition returnedD d r rs a : lst :=
 (removelast (newLv (KR (dP d)) r rs),(Z.to_N a-2)%N,None,None).
Local Opaque KR token bill.
Lemma routed d e rs G g gf z r u :
 let s:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=last (newLv (KR P) r rs) 0 in let a:=token P x g in
 LvD d -> ChD d e -> initialD d e s z u ->
 Firstd d r rs -> roomR d r (length rs) -> 2<=a ->
 thirdGap P gf-bill P x g/15=u /\
 (InvLd d (returnedD d r rs a) -> betweenD d e (returnedD d r rs a) (scaleR e u)).
Proof.
 intros s P x a D (_ & L & K & W) (B & _) F C Y.
 rewrite L,K in W. unfold scaleR,scG. rewrite L,K.
 destruct (exact_fees P x g) as [E U].
 exact (match linkD_carry (dcl d) P (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D (dh e) (dc e) (dlo e)
    W (FF_LfG P) rs G g gf u r a (bill P x g/15) B F C E U with
    | conj eqU more=>conj eqU (more Y) end).
Qed.
Lemma after_tick d ds s t r out :
 TowD (d::ds) -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 tick (d::ds) r (s::t) out ->
 TInv (d::ds) out /\ exists z t', out=z::t' /\
 match rsOf z with []=>True|x::_=>x=r end.
Proof.
 intros D I F T.
 destruct (upT_ok closedTop (d::ds) (dP d) D eq_refl ltac:(intros;discriminate)
     0 r (s::t) [] 0%N out [] T I F) as (_ & H & M).
 split;[exact H|]. destruct out as [|z t'];[destruct M;discriminate|].
 exists z,t'. exact (conj eq_refl (proj1 (proj2 M))).
Qed.
End lin3e257_link.

Module lin3e257_full.
Import lin3e11_inv lin3e41_tow lin3e8_arith lin3e38_up lin3e257_div lin3e257_gate lin3e257_budget lin3e257_link.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e255_tick.tick token lin3e9_unit.KR outR bill lin3e34_tr.B0of enough.
Lemma reset_fields d r rs G g gf x :
 x=outR d r (length rs) ->
 brief (returnedD d r rs (token (dP d) x g)) =
 localNext d r (brief (rs,G,Some g,Some gf)).
Proof.
 intros ->. unfold returnedD,newLv. cbn [brief localNext].
 rewrite removelast_length,trR_length,map_length. reflexivity.
Qed.
Local Transparent enough.
End lin3e257_full.

Module lin3e257_measured.
Import lin3e228_free lin3e227_relay lin3e255_tick lin3e257_budget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition lowD ka w := root ka (ka+5) (ka+6) w.
Local Opaque balanceAt localNext lin3e9_unit.KR lin3e20_zone.Pnx lin3e35_kap.PK tick lin3e257_div.token lin3e229_facts.highLast lin3e257_gate.outR
 lin3e34_tr.B0of.
End lin3e257_measured.

Module lin3e258_scale.
Import lin3e41_tow lin3e228_free lin3e255_clock lin3e27_geo lin3e38_up lin3e257_gate lin3e9_inv lin3e257_budget lin3e39_link lin3e257_link
 lin3e27_cert.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fixedClass d :=
 (dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0.
Lemma class_next d s r :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 hasSpace s -> roomR d r (length (rsOf s)) ->
 InvLd d (slot d r s) /\ Firstd d (scaleR d r) (rsOf (slot d r s)).
Proof.
 intros D C H F Free Cap.
 pose proof (slot_tick d [] s [] r Free Cap) as U.
 destruct (after_tick d [] s [] r _ (conj D (conj I I)) (conj H (conj I I)) F U)
   as (M & z & rest & E & Head).
 injection E as <- _. split;[exact (proj1 M)|].
 destruct F as (A & B & X). pose proof (proj1 (proj2 D)) as L.
 destruct H as ((_ & _ & _ & V) & _).
 change (Forall (fun x=>0<=vL (dlam d) (dkap d) x) (rsOf s)) in V.
 assert (N:0<=vL (dlam d) (dkap d) r).
 { destruct (rsOf s) as [|x xs];[exact X|].
   rewrite X. change (0<=vL (dlam d) (dkap d) (scG (dlam d) (dkap d) x)).
   rewrite vL_scG. apply Z.mul_nonneg_nonneg;[lia|exact (Forall_inv V)]. }
 split;[exact (res_affL _ _ _ _ _ (mZ_pos _) A C)|].
 split.
 - unfold scaleR,scG. unfold vL in N. lia.
 - destruct (rsOf (slot d r s)).
   + unfold scaleR. rewrite vL_scG. nia.
   + rewrite Head. reflexivity.
Qed.
Lemma slot_digit d s r : hasSpace s -> digit (slot d r s)=S (digit s).
Proof. destruct s as [[[rs G] [g|]] [b|]];[contradiction|..];reflexivity. Qed.
End lin3e258_scale.

Module lin3e258_forecast.
Import lin3e41_tow lin3e228_free lin3e255_clock lin3e38_up lin3e257_div lin3e230_cost lin3e257_gate lin3e257_budget lin3e257_forget lin3e258_scale.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition emit d (z:input) : Z :=
 let '(r,(n,_,a,b)):=z in
 match a,b with
 | Some g,Some gf=>thirdGap (dP d) gf-bill (dP d) (outR d r n) g/15
 | _,_=>0
 end%Z.
Definition forecast d r v := emit d (atR d (3-phaseR v) (r,v)).
Local Opaque lin3e255_tick.tick token lin3e9_unit.KR bill outR betweenD scaleR.
Lemma brief_phase s : phaseR (brief s)=digit s.
Proof. destruct s as [[[rs G] [a|]] [b|]];reflexivity. Qed.
End lin3e258_forecast.

Module lin3e259_index.
Import lin3e257_forget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition markerAt A Q := A-2+(Q+1)/2.
Definition clockAt Q := Q mod 4.
Lemma count_up Q q :
 Q/4+(clockAt Q+q)/4=(Q+q)/4.
Proof.
 unfold clockAt. rewrite Nat.add_comm.
 rewrite <-(Nat.div_add (Q mod 4+q) (Q/4) 4) by lia.
 f_equal. pose proof (Nat.div_mod Q 4 ltac:(lia)). lia.
Qed.
Lemma marker_add A Q q :
 markerAt A Q+added (clockAt Q) q=markerAt A (Q+q).
Proof.
 unfold markerAt,added,clockAt.
 replace (Q mod 4 mod 2) with (Q mod 2).
 2:{ symmetry.
     pose proof (Nat.div_mod Q 4 ltac:(lia)) as H.
     replace Q with (Q mod 4+(2*(Q/4))*2) at 2 by lia.
     rewrite Nat.mod_add by lia. reflexivity. }
 pose proof (Nat.div_mod Q 2 ltac:(lia)) as E.
 pose proof (Nat.mod_upper_bound Q 2 ltac:(lia)) as U.
 replace (Q+1) with ((Q mod 2+1)+Q/2*2) by lia.
 replace (Q+q+1) with ((q+(1-Q mod 2))+(Q/2+Q mod 2)*2) by lia.
 rewrite !Nat.div_add by lia.
 destruct (Q mod 2) as [|[|p]];[change ((0+1)/2) with 0|change ((1+1)/2) with 1|];lia.
Qed.
Lemma clock_add Q q : (clockAt Q+q) mod 4=clockAt (Q+q).
Proof. unfold clockAt. apply Nat.add_mod_idemp_l. lia. Qed.
End lin3e259_index.

Module lin3e259_origin.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e19_cert lin3e27_merge lin3e41_tow lin3e39_cyc lin3e27_geo lin3e227_upper
 lin3e237_value lin3e257_exit lin3e27_law lin3e16_child lin3e257_gate lin3e39_link lin3e257_forget.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition undoR d r := (r-dkap d)/dlam d.
Definition priorR d a := Nat.iter a (undoR d).
Definition priorN (a n:nat) := (n-(a+1)/2)%nat.
Definition originLast d a n r := outR d (undoR d (priorR d a r)) (priorN a n -1)%nat.
Definition income d :=
 let P:=dP d in
 EXG (dlam d) (dkap d) (KR P) (tollL P) (128*4^Z.of_nat P)
    (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
    (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)).
Definition originG d x :=
 let L0:=lamNext (dlam d) in
 Z.to_N (4+((income d 1-income d 0)*(x-tauG (dlam d) (dkap d))+L0*income d 0)/(L0*15)).
Lemma undo_scale d r : LvD d -> undoR d (scaleR d r)=r.
Proof.
 intro D. unfold undoR,scaleR,scG. apply exact_quotient;[pose proof (proj1 (proj2 D));lia|ring].
Qed.
Lemma base_last d rs G r :
 LvD d -> rs<>[] -> InvLd d (rs,G,None,None) -> Firstd d r rs ->
 originLast d O (length rs) r=last rs 0.
Proof.
 intros D N (( _ & _ & Geo & _) & _) (_ & _ & E).
 destruct rs as [|x tl];[contradiction|].
 change (dlam d*x+dkap d) with (scaleR d x) in E. rewrite E.
 unfold originLast. change (priorR d O (scaleR d x)) with (scaleR d x).
 rewrite undo_scale by exact D.
 replace (priorN O (length (x::tl))-1)%nat with (length tl) by (unfold priorN;cbn;lia).
 symmetry. exact (exit_value _ _ _ _ (proj1 (proj2 D)) Geo).
Qed.
Definition linked0 d e :=
 lin3e39_cyc.LinkI (dP d) (dlam d) (dkap d) (dh e) (dc e) (dlo e).
Local Opaque KR OGc PEc CD FF.
Lemma recover_G d e rs G u :
 LvD d -> linked0 d e rs G u -> originG d (last rs 0)=G.
Proof.
 intros D (S0a & _).
 set (x:=last rs 0) in *.
 set (L0:=lamNext (dlam d)).
 change (L0*15*(Z.of_N G-4)=
    (income d 1-income d 0)*(x-tauG (dlam d) (dkap d))+L0*income d 0) in S0a.
 assert (A:0<L0).
 { unfold L0,lamNext. apply Z.pow_pos_nonneg;[|lia].
   pose proof (proj1 (proj2 D)). unfold muL. nia. }
 unfold originG. fold L0. rewrite <-S0a.
 rewrite (exact_quotient _ (L0*15) (Z.of_N G-4) ltac:(lia) eq_refl).
 replace (4+(Z.of_N G-4)) with (Z.of_N G) by lia. apply N2Z.id.
Qed.
Definition linkPhi d :=
 let P:=dP d in let q:=(2*S P+2)%nat in
 phiG (dlam d) (dkap d) (KR P) (tollL P) (128*4^Z.of_nat P)
   (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
   (psi (FE q tE) 0) (Z.of_nat (lin3m2_ahalf.cOv q))
   (CD P) (FF (pc3 P)) (phi3 P 0) (final3 P)
   (Z.of_nat (debc (pc3 P))+U16' P).
Definition incoming d a n r :=
 let x:=originLast d a n r in (15*Z.of_N (originG d x)+linkPhi d x)/15.
Definition recover d a n r :=
 let x:=originLast d a n r in
 snd (atR d a (priorR d a r,(priorN a n,originG d x,None,None))).
Lemma recover_initial d e rs G u r :
 LvD d -> rs<>[] -> InvLd d (rs,G,None,None) -> Firstd d r rs ->
 linked0 d e rs G u ->
 recover d O (length rs) r=(length rs,G,None,None) /\ incoming d O (length rs) r=u.
Proof.
 intros D N H F B. unfold recover,incoming. rewrite (base_last d rs G r D N H F),
   (recover_G _ _ _ _ _ D B).
 split.
 - replace (priorN O (length rs)) with (length rs) by (unfold priorN;cbn;lia). reflexivity.
 - apply exact_quotient;[lia|exact (proj1 (proj2 B))].
Qed.
End lin3e259_origin.

Module lin3e259_move.
Import lin3e11_inv lin3e41_tow lin3e228_free lin3e41_cyc lin3e255_clock lin3e8_arith lin3e34_tr lin3e38_up lin3e257_gate lin3e257_budget
 lin3e257_forget lin3e259_origin lin3e258_scale.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma prior_slot d s r :
 hasSpace s ->
 priorN (digit (slot d r s)) (length (rsOf (slot d r s)))=
 priorN (digit s) (length (rsOf s)).
Proof.
 destruct s as [[[rs G] [g|]] [b|]];[contradiction|..].
 all:intro H;cbn [slot plS mgS digit rsOf fst];unfold newL;
   rewrite ?removelast_length,trR_length,length_map;unfold priorN;cbn;lia.
Qed.
Lemma prior_scale d r a :
 LvD d -> priorR d (S a) (scaleR d r)=priorR d a r.
Proof. intro D. unfold priorR. rewrite Nat.iter_succ_r,undo_scale by exact D. reflexivity. Qed.
Definition reconstructed d a n r :=
 let x:=originLast d a n r in
 atR d a (priorR d a r,(priorN a n,originG d x,None,None)).
Definition determined d s u :=
 InvLd d s /\ rsOf s<>[] /\
 forall r, Firstd d r (rsOf s) ->
 reconstructed d (digit s) (length (rsOf s)) r=(r,brief s) /\
 incoming d (digit s) (length (rsOf s)) r=u.
Lemma unique_balance d r r' rs :
 rs<>[] -> Firstd d r rs -> Firstd d r' rs -> r=r'.
Proof.
 intros H (_ & _ & A) (_ & _ & B).
 destruct rs;[contradiction|exact (eq_trans A (eq_sym B))].
Qed.
Lemma slot_nonempty d s r :
 rsOf s<>[] -> rsOf (slot d r s)<>[].
Proof.
 destruct s as [[[rs G] [g|]] [b|]];intros H E;
  apply (f_equal (@length Z)) in E;cbn [rsOf slot plS mgS fst] in E;
  unfold newL in E;rewrite ?removelast_length,trR_length,length_map in E;
  destruct rs;first [contradiction|discriminate].
Qed.
Local Opaque originG outR localNext scaleR.
Lemma determined_slot d s u r :
 LvD d -> fixedClass d -> determined d s u ->
 Firstd d r (rsOf s) -> roomR d r (length (rsOf s)) -> hasSpace s ->
 determined d (slot d r s) u.
Proof.
 intros D C (I0 & N & M) F A H.
 destruct (class_next d s r D C I0 F H A) as [Y V].
 pose proof (slot_nonempty d s r N) as T.
 split;[exact Y|]. split;[exact T|].
 intros r' Q. rewrite (unique_balance d r' _ _ T Q V).
 destruct (M r F) as [B E].
 unfold reconstructed,incoming,originLast in B,E |- *.
 rewrite (prior_slot d s r H),(slot_digit d s r H),prior_scale by exact D.
 split;[|exact E].
 unfold atR in B |- *. rewrite Nat.iter_succ,B.
 unfold moveR. cbn [fst snd]. rewrite (slot_next d s r D I0 F H). reflexivity.
Qed.
End lin3e259_move.

Module lin3e259_linked.
Import lin3e41_tow lin3e255_clock lin3e34_tr lin3e38_up lin3e257_budget lin3e259_origin lin3e258_scale lin3e259_move.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma determined_initial d e rs G u :
 LvD d -> rs<>[] -> InvLd d (rs,G,None,None) -> linked0 d e rs G u ->
 determined d (rs,G,None,None) u.
Proof.
 intros D N H B. split;[exact H|]. split;[exact N|]. intros r F.
 destruct (recover_initial d e rs G u r D N H F B) as [E A].
 split;[|exact A].
 change ((r,recover d 0 (length rs) r)=(r,(length rs,G,None,None))). rewrite E. reflexivity.
Qed.
Local Opaque determined initialD lin3e9_unit.KR lin3e35_kap.PK.
Theorem linked_determined d e s u :
 LvD d -> fixedClass d -> betweenD d e s u -> determined d s u.
Proof.
 intros D K (rs & G & H & N & B & U).
 pose proof (determined_initial d e rs G u D N H B) as Z0.
 destruct U as [->|(a & A & CA & U)];[exact Z0|].
 set (s0:=((rs,G,None,None):lst)).
 pose proof (determined_slot d s0 u a D K Z0 A CA I) as Z1.
 destruct U as [->|(b & B1 & CB & U)];[exact Z1|].
 set (s1:=slot d a s0).
 pose proof (determined_slot d s1 u b D K Z1 B1 CB I) as Z2.
 destruct U as [->|(c & C & CC & ->)];[exact Z2|].
 exact (determined_slot d (slot d b s1) u c D K Z2 C CC I).
Qed.
Theorem linked_summary d e s u r :
 LvD d -> fixedClass d -> betweenD d e s u -> Firstd d r (rsOf s) ->
 let a:=digit s in let n:=length (rsOf s) in
 recover d a n r=brief s /\ incoming d a n r=u.
Proof.
 intros D K B F a n.
 destruct (proj2 (proj2 (linked_determined _ _ _ _ D K B)) r F) as [E A].
 split;[exact (f_equal (@snd Z fields) E)|exact A].
Qed.
End lin3e259_linked.

Module lin3e259_shape.
Import lin3e38_up lin3e257_budget lin3e257_forget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma marker_brief s : markers (brief s)=length (rsOf s).
Proof. destruct s as [[[rs G] a] b]. reflexivity. Qed.
Local Opaque betweenD.
End lin3e259_shape.

Module lin3e259_trail.
Import lin3e41_tow lin3e27_geo lin3e34_tr lin3e38_up lin3e257_exit lin3e257_gate lin3e257_budget lin3e259_origin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition trailAt d r := outR d (undoR d r).
Definition rebuildOne d r (v:fields) : lst :=
 let '(n,G,a,b):=v in (map (trailAt d r) (seq 0 n),G,a,b).
Lemma trail_value d r x xs j :
 LvD d -> GeoL (dlam d) (dkap d) (x::xs) ->
 Firstd d r (x::xs) -> j<=length xs ->
 nth j (x::xs) 0%Z=trailAt d r j.
Proof.
 intros D G (_ & _ & E) L. pose proof (proj1 (proj2 D)) as B.
 change (r=scaleR d x) in E. unfold trailAt. rewrite E,undo_scale by exact D.
 unfold outR,exitR. rewrite <-(geoL_nth _ _ _ _ _ G L).
 rewrite Z.mul_comm,Z.div_mul by (apply Z.pow_nonzero;lia).
 symmetry. apply exact_quotient;[lia|unfold vL;ring].
Qed.
Theorem one_exact d r s :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) -> rebuildOne d r (brief s)=s.
Proof.
 destruct s as [[[rs G] a] b]. intros D ((_ & _ & H & _) & _) F.
 assert (E:map (trailAt d r) (seq 0 (length rs))=rs).
 { symmetry. apply nth_ext with (d:=0%Z) (d':=trailAt d r 0).
   - rewrite length_map,length_seq. reflexivity.
   - intros j J. rewrite map_nth,seq_nth by exact J.
     destruct rs as [|x xs];[inversion J|].
     exact (trail_value d r x xs j D H F ltac:(cbn [length] in J;lia)). }
 cbn [rebuildOne brief]. rewrite E. reflexivity.
Qed.
Local Opaque betweenD incoming recover rebuildOne.
End lin3e259_trail.

Module lin3e261_last.
Import lin3e9_unit lin3e11_inv lin3e41_tow lin3e38_up lin3e27_geo lin3e8_arith lin3e41_cyc lin3e257_exit lin3e257_gate.
Local Open Scope Z_scope.
Lemma penultimate d s r :
 let rs:=rsOf s in let xs:=removelast (newLv (KR (dP d)) r rs) in
 LvD d -> InvLd d s -> Firstd d r rs -> (0<length rs)%nat ->
 xs<>[] /\ last xs 0=outR d r (length rs-1).
Proof.
 intros rs xs D ((_ & _ & G & _) & _) (_ & _ & H) J.
 change (GeoL (dlam d) (dkap d) rs) in G.
 pose proof (proj1 (proj2 D)) as L.
 assert (B:match rs with []=>True|x::_=>
     vL (dlam d) (dkap d) r=dlam d*vL (dlam d) (dkap d) x end).
 { destruct rs;[exact I|apply (vL_aff _ L);exact H]. }
 pose proof (GeoL_removelast _ _ _ (proj1 (geoL_next _ _ (KR (dP d)) _ r G B))) as T.
 change (GeoL (dlam d) (dkap d) xs) in T.
 assert (E:length xs=length rs).
 { unfold xs,newLv. rewrite removelast_length,trR_length,map_length. lia. }
 assert (U:exists ys, xs=r::ys).
 { unfold xs,newLv. destruct (map _ _) as [|z t] eqn:Z0.
   - apply (f_equal (@length Z)) in Z0. rewrite length_map in Z0. cbn in Z0. lia.
   - destruct t; eexists;reflexivity. }
 destruct U as [ys ->]. split;[discriminate|].
 rewrite <-E. replace (length (r::ys)-1)%nat with (length ys) by (cbn;lia).
 exact (exit_value _ _ _ _ L T).
Qed.
Definition joins d e :=
 linkGB (dP d) (dlam d) (dkap d) (dh e) (dc e) (dlo e).
Lemma joins_last d e xs x G :
 xs<>[] -> last xs 0=x -> joins d e [x] G=true -> joins d e xs G=true.
Proof.
 intros H <-. destruct xs as [|y ys];[contradiction|]. intro B. exact B.
Qed.
End lin3e261_last.

Module lin3e261_pay.
Import lin3e41_tow lin3e257_gate lin3e257_budget lin3e257_link lin3e257_forget lin3e258_forecast lin3e261_last lin3e261_birth lin3e257_div.
Local Open Scope Z_scope.
Definition payment d r (v:fields) :=
 let '(n,_,a,_):=v in
 match a with Some g=>token (dP d) (outR d r n) g | None=>0 end.
Definition birthOK d e r v :=
 (0<markers v)%nat /\ seedRoom e (forecast d r v) /\
 joins d e [outR d r (markers v-1)] (Z.to_N (payment d r v)-2)%N=true.
Definition retained d r rs v :=
 returnedD d r rs (payment d r v).
Local Opaque outR token bill lin3e9_unit.KR lin3e230_cost.thirdGap joins seedRow lin3e34_tr.B0of.
End lin3e261_pay.

Module lin3e263_age.
Import lin3e257_forget lin3e259_index.
Local Open Scope nat_scope.
Inductive origin : Type :=
 | established (A below skipped:nat)
 | created.
Definition countAt mode Q :=
 match mode with
 | established a _ _=>markerAt a Q
 | created=>(Q-1)/2
 end.
Definition older mode :=
 match mode with
 | established a (S h) b=>established (a/4) h b
 | _=>created
 end.
Definition omitted mode :=
 match mode with established _ O b=>b | _=>0 end.
Definition upperTime mode Q := Q/4-omitted mode.
Definition active mode Q := match mode with created=>0<Q | _=>True end.
Lemma marker_created Q q :
 0<Q -> countAt created Q+added (clockAt Q) q=countAt created (Q+q).
Proof.
 intro H. pose proof (marker_add 2 Q q) as E.
 unfold markerAt in E. change (2-2) with 0 in E.
 unfold countAt.
 assert (P:forall x,0<x -> (x+1)/2=(x-1)/2+1).
 { intros x L. replace (x+1) with (x-1+1*2) by lia. rewrite Nat.div_add by lia. reflexivity. }
 rewrite !P in E by lia. lia.
Qed.
Lemma marker_step mode Q q :
 active mode Q -> countAt mode Q+added (clockAt Q) q=countAt mode (Q+q).
Proof. destruct mode;[intro;apply marker_add|apply marker_created]. Qed.
Lemma next_free mode Q :
 clockAt Q<3 -> upperTime mode (Q+1)=upperTime mode Q.
Proof.
 intro P. unfold upperTime. rewrite <-count_up.
 rewrite (Nat.div_small (clockAt Q+1) 4 ltac:(lia)). lia.
Qed.
Lemma next_full mode Q :
 clockAt Q=3 -> omitted mode<=Q/4 ->
 upperTime mode (Q+1)=upperTime mode Q+1.
Proof. intros E L. unfold upperTime. rewrite <-count_up,E. change ((3+1)/4) with 1. lia. Qed.
End lin3e263_age.

Module lin3e263_scheme.
Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_budget lin3e257_forget lin3e258_forecast lin3e259_index lin3e257_free lin3e263_age lin3e259_origin
 lin3e259_linked lin3e259_trail lin3e259_shape lin3e258_scale lin3e257_counts.
Local Open Scope nat_scope.
Definition dated mode Q v :=
 active mode Q /\ phaseR v=clockAt Q /\ markers v=countAt mode Q.
Fixpoint timed (ds:list ldat) (ss:list lst) mode Q top {struct ds} : Prop :=
 match ds,ss with
 | _::tail,s::t=>
   dated mode Q (brief s) /\
   match tail with
   | []=>t=[] /\ brief s=top
   | _::_=>timed tail t (older mode) (upperTime mode Q) top
   end
 | _,_=>False
 end.
Definition valueAt d (tail:list ldat) mode Q r top :=
 match tail with
 | []=>top
 | _::_=>recover d (clockAt Q) (countAt mode Q) r
 end.
Fixpoint buildAt ds mode Q r top {struct ds} : list lst :=
 match ds with
 | []=>[]
 | d::tail=>rebuildOne d r (valueAt d tail mode Q r top)::
    buildAt tail (older mode) (upperTime mode Q)
          (incoming d (clockAt Q) (countAt mode Q) r) top
 end.
Lemma timed_length ds ss mode Q top :
 timed ds ss mode Q top -> length ds=length ss.
Proof.
 revert ss mode Q. induction ds as [|d ds IH];intros [|s ss] mode Q T;try contradiction.
 destruct T as [_ H]. destruct ds;[destruct H as [-> _];reflexivity|].
 exact (f_equal S (IH ss _ _ H)).
Qed.
Local Opaque incoming recover clockAt countAt rebuildOne betweenD.
Theorem build_correct d ds s t mode Q r top :
 TowD (d::ds) -> fixedClass d -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 timed (d::ds) (s::t) mode Q top ->
 buildAt (d::ds) mode Q r top=s::t.
Proof.
 revert d s t mode Q r. induction ds as [|f ds IH];intros d s t mode Q r D K T F X.
 - destruct X as (_ & -> & <-). exact (f_equal (fun z=>[z]) (one_exact d r s (proj1 D) (proj1 T) F)).
 - destruct X as ((_ & P & M) & Y).
   destruct t as [|z t];[contradiction|].
   pose proof (proj1 (proj2 D)) as C.
   destruct (link_exists _ _ _ _ _ _ C T) as (u & L).
   destruct (linked_summary d f s u r (proj1 D) K (proj1 L) F) as [B U].
   rewrite brief_phase in P. rewrite marker_brief in M. rewrite P,M in B,U.
   change (rebuildOne d r (recover d (clockAt Q) (countAt mode Q) r)::
      buildAt (f::ds) (older mode) (upperTime mode Q)
      (incoming d (clockAt Q) (countAt mode Q) r) top=s::z::t).
   rewrite B,U,(one_exact d r s (proj1 D) (proj1 T) F). f_equal.
   exact (IH f z t _ _ _ (proj2 (proj2 D)) (proj2 (proj2 (proj2 C)))
      (proj2 (proj2 T)) (initial_first _ _ _ _ _ C L) Y).
Qed.
End lin3e263_scheme.

Module lin3e263_rule.
Import lin3e228_free lin3e41_tow lin3e38_up lin3e34_tr lin3e255_clock lin3e257_gate lin3e257_budget lin3e257_full lin3e257_forget lin3e258_forecast
 lin3e259_index lin3e261_birth lin3e261_pay lin3e263_age lin3e263_scheme.
Local Open Scope nat_scope.
Definition fullAt Q := Nat.eqb (clockAt Q) 3.
Fixpoint extra (ds:list ldat) (e:ldat) mode Q {struct ds} :=
 match ds with
 | []=>[e]
 | _::tail=>if fullAt Q then extra tail e (older mode) (upperTime mode Q) else []
 end.
Fixpoint topAfter ds e mode Q r top {struct ds} :=
 match ds with
 | []=>brief (seedRow e r)
 | d::tail=>
   let v:=valueAt d tail mode Q r top in
   if fullAt Q then topAfter tail e (older mode) (upperTime mode Q) (forecast d r v) top
   else match tail with []=>localNext d r v | _::_=>top end
 end.
Lemma extra_cases ds e mode Q : extra ds e mode Q=[] \/ extra ds e mode Q=[e].
Proof.
 revert mode Q. induction ds as [|d ds IH];intros mode Q;[right;reflexivity|].
 cbn [extra]. destruct (fullAt Q);[apply IH|left;reflexivity].
Qed.
Lemma dated_step d mode Q r v :
 dated mode Q v -> dated mode (Q+1) (localNext d r v).
Proof.
 intros (A & P & M). change (dated mode (Q+1) (snd (atR d 1 (r,v)))).
 unfold dated. rewrite markers_at,phase_at,P,M,clock_add,marker_step by exact A.
 split;[destruct mode;[exact I|cbn;lia]|split;reflexivity].
Qed.
Lemma free_step d mode Q s r :
 LvD d -> InvLd d s -> Firstd d r (rsOf s) ->
 dated mode Q (brief s) -> fullAt Q=false -> localOK d r (brief s) ->
 hasSpace s /\ roomR d r (length (rsOf s)) /\
 dated mode (Q+1) (brief (slot d r s)) /\
 upperTime mode (Q+1)=upperTime mode Q.
Proof.
 intros D H F A C U. unfold fullAt in C. apply Nat.eqb_neq in C.
 pose proof (proj1 (proj2 A)) as P. rewrite brief_phase in P.
 assert (B:hasSpace s) by (destruct s as [[[xs G] [g|]] [gf|]];try exact I;exact (C (eq_sym P))).
 split;[exact B|]. split.
 - apply (proj2 (scalar_room d s r D H F)).
   destruct s as [[[xs G] [g|]] [gf|]];exact (proj1 U).
 - rewrite (slot_next d s r D H F B). split;[exact (dated_step d mode Q r _ A)|].
   apply next_free. pose proof (digit_lt s). lia.
Qed.
Lemma dated_reset d mode Q r rs G g gf :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 dated mode Q v ->
 dated mode (Q+1) (brief (retained d r rs v)).
Proof.
 intros s v A. pose proof (dated_step d mode Q r _ A) as N.
 pose proof (reset_fields d r rs G g gf _ (eq_refl (outR d r (length rs)))) as V.
 fold s v in V. rewrite <-V in N. exact N.
Qed.
End lin3e263_rule.

Module lin3e263_period.
Import lin3e259_index lin3e263_age lin3e263_rule lin3e259_block.
Local Open Scope nat_scope.
Lemma times_four Q m :
 Nat.divide (4*m) (Q+1) <-> fullAt Q=true /\ Nat.divide m (Q/4+1).
Proof.
 unfold fullAt,clockAt. rewrite Nat.eqb_eq.
 pose proof (Nat.div_mod Q 4 ltac:(lia)). pose proof (Nat.mod_upper_bound Q 4 ltac:(lia)).
 split.
 - intros [k E]. replace (k*(4*m)) with (4*(k*m)) in E by ring.
   split;[lia|exists k;lia].
 - intros [E [k F]]. exists k. replace (k*(4*m)) with (4*(k*m)) by ring. lia.
Qed.
Lemma created_period ds e Q :
 extra ds e created Q=[e] <-> Nat.divide (4^length ds) (Q+1).
Proof.
 revert Q. induction ds as [|d ds IH];intro Q.
 - split;[intro;exists (Q+1);change (Q+1=(Q+1)*1);lia|reflexivity].
 - change (length (d::ds)) with (S (length ds)). rewrite Nat.pow_succ_r,times_four by lia.
   cbn [extra older]. unfold upperTime. cbn [omitted]. rewrite Nat.sub_0_r.
   destruct (fullAt Q);[rewrite IH;tauto|split;[discriminate|intros [H _];discriminate]].
Qed.
Theorem growth_period d f ds e A skipped Q :
 16*skipped<=Q ->
 (extra (d::f::ds) e (established A 1 skipped) Q=[e] <->
   Nat.divide (4^length (d::f::ds)) (Q-16*skipped+1)).
Proof.
 intro H. set (R:=Q-16*skipped).
 assert (E:Q=R+skipped*4*4) by (unfold R;lia).
 assert (D:Q/4=R/4+skipped*4).
 { rewrite E,Nat.div_add by lia. reflexivity. }
 assert (T:fullAt Q=fullAt R).
 { unfold fullAt,clockAt. rewrite E,Nat.mod_add by lia. reflexivity. }
 assert (T':fullAt (Q/4)=fullAt (R/4)).
 { unfold fullAt,clockAt. rewrite D,Nat.mod_add by lia. reflexivity. }
 assert (Z0:Q/4/4-skipped=R/4/4).
 { rewrite D,Nat.div_add by lia. lia. }
 change (4^length (d::f::ds)) with (4*(4*4^length ds)).
 rewrite !times_four.
 cbn [extra older]. unfold upperTime. cbn [omitted]. rewrite Nat.sub_0_r,T,T',Z0.
 destruct (fullAt R), (fullAt (R/4));try solve [split;[discriminate|intros [U V];congruence]].
 - rewrite created_period. tauto.
 - split;[discriminate|intros [_ [U _]];discriminate].
Qed.
Definition firstTime h b := 16*b+4^h-1.
Definition boundaryChunk h b A := 2*pairsAt A (firstTime h b).
Theorem first_growth d f ds e A b :
 let tower:=d::f::ds in let h:=length tower in let mode:=established A 1 b in
 extra tower e mode (firstTime h b)=[e] /\
 (forall Q,16*b<=Q<firstTime h b -> extra tower e mode Q=[]) /\
 boundaryChunk h b A+8=16*A+128*b+8*4^h.
Proof.
 intros tower h mode. assert (P:0<4^h) by (pose proof (Nat.pow_nonzero 4 h ltac:(lia));lia).
 split.
 - apply (proj2 (growth_period d f ds e A b (firstTime h b) ltac:(unfold firstTime;lia))).
   exists 1. fold tower h. unfold firstTime. lia.
 - split.
   + intros Q J. destruct (extra_cases tower e mode Q) as [E|E];[exact E|].
     destruct (proj1 (growth_period d f ds e A b Q (proj1 J)) E) as [k K].
     fold tower h in K. unfold firstTime in J. destruct k;nia.
   + unfold boundaryChunk,pairsAt,firstTime. lia.
Qed.
End lin3e263_period.

Module lin3e264_layout.
Import lin3e41_tow lin3e263_age lin3e263_rule lin3e263_period lin3e264_height.
Local Open Scope nat_scope.
Definition extraCount b Q := height (Q-16*b)-2.
Definition layout (d f:ldat) (profile:nat->ldat) b Q :=
 d::f::map profile (seq 0 (extraCount b Q)).
Lemma layout_length d f profile b Q :
 length (layout d f profile b Q)=height (Q-16*b).
Proof.
 unfold layout,extraCount. cbn [length]. rewrite length_map,length_seq.
 pose proof (proj1 (height_band (Q-16*b))). lia.
Qed.
Lemma layout_next d f profile A b Q :
 let ds:=layout d f profile b Q in let e:=profile (extraCount b Q) in
 16*b<=Q ->
 ds++extra ds e (established A 1 b) Q=layout d f profile b (Q+1).
Proof.
 intros ds e H. set (x:=Q-16*b) in *.
 pose proof (growth_period d f (map profile (seq 0 (extraCount b Q))) e A b Q H) as E.
 change (extra (layout d f profile b Q) e (established A 1 b) Q=[e] <->
    Nat.divide (4^length (layout d f profile b Q)) (x+1)) in E.
 rewrite layout_length in E. fold x ds in E. rewrite height_div in E.
 assert (R:Q+1-16*b=x+1) by (unfold x;lia).
 change (ds++extra ds e (established A 1 b) Q=d::f::map profile (seq 0 (height (Q+1-16*b)-2))).
 rewrite R,height_tick. destruct (Nat.eqb_spec (x+1) (4^height x)) as [Same|n].
 - rewrite (proj2 E Same).
   replace (S (height x)-2) with (extraCount b Q+1)
      by (unfold extraCount;fold x;pose proof (proj1 (height_band x));lia).
   rewrite seq_app,map_app,Nat.add_0_l. reflexivity.
 - destruct (extra_cases ds e (established A 1 b) Q) as [T|T].
   + rewrite T,app_nil_r. reflexivity.
   + contradiction (n (proj1 E T)).
Qed.
End lin3e264_layout.

Module lin3e268_sizes.
Import lin3e41_tow lin3e41_fin lin3e255_tick lin3e221_start lin3e264_height lin3e264_layout lin3e257_measured lin3e268_profile lin3e137_cnt.
Local Open Scope nat_scope.
Local Opaque higher needs.
Lemma rows_ok ka a b w z m :
 3<=ka -> covered ka (z+m) -> TowD (map (higher ka a b w) (seq z m)).
Proof.
 revert z. induction m as [|m IH];intros z K C;[exact I|].
 cbn [seq map]. split;[apply higher_ok;[exact K|intro L;apply C;lia]|].
 split.
 - destruct m as [|m];[exact I|]. apply higher_adjacent;[exact K|intro L;apply C;lia].
 - apply IH;[exact K|]. replace (S z+m) with (z+S m) by lia. exact C.
Qed.
Lemma all_sizes ka a b w v x u y n :
 3<=ka -> covered ka n ->
 TowD (lowD ka v::d3K ka x u y::map (higher ka a b w) (seq 0 n)).
Proof.
 intros K C. split;[apply root_ok;exact K|].
 split;[apply ch23_K;exact K|]. split;[exact (lvg3_T ka K)|].
 split.
 - destruct n as [|n];[exact I|]. exact (ch34_K ka x u y a b w K).
 - exact (rows_ok ka a b w 0 n K C).
Qed.
Lemma extra_mono b Q Q' : Q<=Q' -> extraCount b Q<=extraCount b Q'.
Proof.
 intro H. unfold extraCount,height. apply Nat.sub_le_mono_r.
 apply Nat.max_le_compat_l. apply le_n_S. apply Nat.div_le_mono;[lia|].
 apply Nat.log2_le_mono. lia.
Qed.
Lemma chunks_five : Z.of_nat count5=1957%Z.
Proof.
 unfold count5. destruct cntF_vals as (_ & E & _).
 rewrite (lin3e210_six.count 2 eq_refl). exact E.
Qed.
End lin3e268_sizes.

Module lin3e326_suffix.
Import lin3e221_loop lin3e26_step lin3e35_kap lin3e36_res lin3e36_resK lin3e30_gen lin3e78_old lin3e79_pop lin3e16_res lin3e21_res lin3e35_hcr.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition last_left ka a l :=
 resN l [(nk (P0K ka) (dK ka) (G0K ka) a,Wk (P0K ka) (dK ka) (G0K ka) a)].
Lemma tail_chunks ka l k a : 3<=ka ->
 resN l (map (lin3e78_old.chk ka) (seq (i0K ka+a) (2*k+1)))=
 resS26 (last_left ka (a+2*k) l) (chks (P0K ka) (dK ka) (G0K ka) a k).
Proof.
 intro H. revert a. induction k as [|k IH];intro a.
 - replace (a+2*0) with a by lia. change (2*0+1) with 1. cbn [seq map]. rewrite (proj1 (lin3e79_pop.chk_shift ka a H)). reflexivity.
 - replace (2*S k+1) with (S (S (2*k+1))) by lia.
   cbn [seq map]. rewrite (proj1 (lin3e79_pop.chk_shift ka a H)).
   replace (S (i0K ka+a)) with (i0K ka+S a) by lia.
   rewrite (proj1 (lin3e79_pop.chk_shift ka (S a) H)).
   replace (S (i0K ka+S a)) with (i0K ka+S (S a)) by lia.
   cbn [resN chks chk6 resS26]. rewrite IH.
   replace (a+2*S k) with (S (S a)+2*k) by lia. reflexivity.
Qed.
Lemma tail_pending ka N l k a u :
 3<=ka -> 2*k+1=i0K ka+a -> N=2*k+2*u+1 ->
 pending ka N k l=
 resS26 (last_left ka (a+2*u) l) (chks (P0K ka) (dK ka) (G0K ka) a u).
Proof.
 intros K E L. unfold pending. rewrite E. replace (N-2*k) with (2*u+1) by lia.
 exact (tail_chunks ka l u a K).
Qed.
End lin3e326_suffix.

Module lin3e327_plan.
Import lin3e35_kap lin3e36_res lin3e36_resK lin3e92_inv lin3e108_l1s lin3e37_lean lin3e259_block lin3e221_start lin3e268_sizes lin3e134_fast
 lin3e134_inst.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition five_plan := map fst (endW 5 23 108).
Lemma plan_size : length five_plan=108 /\ trlN 433 five_plan=3.
Proof. vm_compute. split;reflexivity. Qed.
Lemma fit_last : fitsK 5 1953.
Proof.
 unfold fitsK. assert (P:Z.of_nat (PbK 5)=7848%Z) by (vm_compute;reflexivity).
 change (i0K 5) with 4. lia.
Qed.
Lemma tail_count : count5=2*S (S (pairsAt 8 201))+2*108+1.
Proof. pose proof chunks_five as C. change (count5=1957). lia. Qed.
Lemma tail_price : expOK 1739 (433+1).
Proof. unfold expOK. lia. Qed.
Lemma plan_ok Gx : (L6K 5<=Gx)%N -> trlOK 5 1739 433 Gx five_plan.
Proof. exact (l5_trl 433 Gx (le_n _) tail_price). Qed.
End lin3e327_plan.

Module lin3e330_five.
Import String lin3e259_block lin3e94_trunc lin3e108_l1s lin3e326_suffix lin3e327_plan lin3e330_generate lin3e206_single lin3e96_ind.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque currentR lin3e257_gate.outR five_plan trlN lin3e137_cnt.cntA.
Definition h5 := indexAt 8 (196+5+2).
Definition f5 := waitingAt 8 (196+5+2).
Definition g5 := trlG 5 (start_gap 5 h5 f5) five_plan.
Definition runs5 w R := generated 5 h5 f5 1739 433 five_plan w R.
Lemma retain_single m b t g R c :
 Nat.even m=true -> 1<=t ->
 TrS (S m+2) (nnL m) t g [] R (last_left (S m+2) (nnL m) (Lres m b)) c ->
 single m b t g [] R c.
Proof. intros E B. unfold nnL,Lres. rewrite E. exact (fun H => conj B H). Qed.
Local Opaque lin3e259_block.indexAt lin3e259_block.waitingAt Lres last_left nnL start_gap generated trlG TrS.
End lin3e330_five.

Module lin3e332_test.
Import lin3e35_kap lin3e37_lean lin3e123_chk lin3e331_unit lin3e327_plan lin3e123_data lin3e332_fast lin3e331_pack lin3e332_schedule lin3perf_tok
 lin3perf_tab.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition lead5 := [send 5 1955 3; send 5 1955 4; L6K 5].
Definition walk5 := schedule 5 1741 432 (L6K 5) [] (tl five_plan).
Definition finalA := Z.to_N ((14-quick 5 1741 434)/3).
Definition pending5 := send 5 1739 434.
Definition corrected r :=
 A [g 1 31396 31397;g 1 31396 31397;d 1 15696;d 0 1] 1 31393 31394 :: tl (r5_xs r).
Definition first_classes := firstn 108 (corrected 0%Z).
Definition packed5 :=
 match pack 5 lead5 walk5 with
 | Some (ks,gs) => Some (ks++[packA gs (PK 5) finalA])
 | None => None end.
Definition test5 :=
 match packed5 with
 | None => false
 | Some ks => kobsb ks first_classes && gapb pending5 1 31396 31397 end.
Definition tm5 : Z := Eval vm_compute in tmod 5.
Lemma tm5_ok : tm5 = tmod 5. Proof. vm_cast_no_check (eq_refl tm5). Qed.
Definition lead5' : list av := let s := asend 5 tm5 (ladT 440) 1955 in [s 3; s 4; A6 (PK 5)].
Definition final' : av := along tm5 (tk 5 (ladT 440) 1741 434).
Definition short5 : bool :=
 (atable 5 tm5 (ladT 440) lead5' 1741 432 (tl five_plan) final' first_classes && agap 5 (asend 5 tm5 (ladT 440) 1739 434) 1 31396 31397)%bool.
Lemma short5_ok : short5 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Opaque pack atable agap kobsb gapb schedule asched.
Lemma table_ok : test5=true.
Proof.
 assert (H1 : (200 <= lin3e83_law.pK 5)%Z) by (apply Z.leb_le; vm_compute; reflexivity).
 assert (H2 : (0 <= 320 * lin3e83_law.uK 5 + 103 <= 2 ^ 100)%Z) by (split; apply Z.leb_le; vm_compute; reflexivity).
 assert (H3 : (0 <= 1479 * lin3e83_law.cqK 5)%Z) by (apply Z.leb_le; vm_compute; reflexivity).
 pose proof (tk_ok 5 H1 H2 H3 440) as T.
 assert (P : Forall2 (Rv 5) lead5 lead5').
 { unfold lead5, lead5'. cbv zeta. unfold asend, send.
   do 2 (apply Forall2_cons; [apply (aemit_ok 5 H1 tm5 tm5_ok); apply T|]). apply Forall2_cons; [unfold Rv; reflexivity|apply Forall2_nil]. }
 pose proof short5_ok as S. unfold short5 in S. apply andb_prop in S as [S1 S2].
 pose proof (atable_ok 5 H1 H2 H3 440 tm5 tm5_ok lead5 lead5' 1741 432 (tl five_plan) finalA final' first_classes P (along_ok 5 H1 tm5 tm5_ok _ _ (T _ _)) S1) as M.
 assert (G : gapb pending5 1 31396 31397 = true).
 { refine (agap_ok 5 H1 _ _ _ _ _ _ S2). apply (aemit_ok 5 H1 tm5 tm5_ok). apply T. }
 unfold test5, packed5, walk5. set (o := pack 5 lead5 _) in M |- *. clearbody o. destruct o as [[ks gs]|]; [|discriminate M]. rewrite M, G. reflexivity.
Qed.
End lin3e332_test.

Module lin3e332_link.
Import lin3e332_test String.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope nat_scope. Local Open Scope list_scope.
Definition left_to_match := skipn 109 (corrected 0%Z).
Local Opaque first_classes corrected left_to_match lin3e123_data.r5_ss lin3e109_gh.rrOf lin3e96_ind.nnL.
End lin3e332_link.

Module lin3e333_frozen.
Import lin3b2_rle lin3e221_full lin3e20_zone lin3e35_kap lin3e213_pair lin3e220_choice lin3e330_generate lin3e51_sweepv lin3e111_item lin3e123_tg
 lin3e123_chk lin3e9_inv lin3e77_real lin3e330_five lin3e332_link lin3e123_data.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition fgap ka h f w := N.of_nat (residueM ka (h+2) (2+S f) w).
Definition fsize ka := 2*PK ka+3.
Lemma frozen_obj ka h f w R :
 den (start_runs ka h f w R) 0inf =
 itemsV [XO (OB (fsize ka) (fgap ka h f w))] (den R 0inf).
Proof.
 rewrite <-start_den. unfold frozenM,fgap. cbn [itemsV objsV]. rewrite Nat2N.id.
 replace (sizeM ka) with (S (fsize ka)) by (unfold sizeM,PEof,fsize;lia).
 apply WOv_fzB. unfold fsize. lia.
Qed.
Definition older_classes := skipn 2 left_to_match.
Definition frozen_ok w :=
 inItB (XO (OB (fsize 5) (fgap 5 h5 f5 w))) (toIt (B 31395 3 125588 125589)).
Lemma two_items a b its r :
 trailR [a] (itemsV [b] (itemsV its r))=itemsV (XM a::b::its) r.
Proof. destruct b;reflexivity. Qed.
Local Opaque start_gap fgap fsize left_to_match older_classes.
End lin3e333_frozen.

Module lin3e334_five.
Import String lin3e334_record.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e259_block.currentR lin3e137_cnt.cntA lin3e259_block.indexAt lin3e259_block.waitingAt lin3e96_ind.Lres emitted lin3e96_ind.nnL
 lin3e94_trunc.TrS.
Definition placed5 := emitted 5 8 201.
End lin3e334_five.

Module lin3e335_after.
Import lin3e212_merge lin3e20_zone lin3e35_kap lin3e213_pair lin3e220_choice lin3e220_merge lin3e123_chk lin3e42_fast lin3e330_five lin3e333_return
 lin3e334_value lin3e220_branches lin3e333_frozen lin3e335_money lin3e335_child lin3e334_five lin3e334_record.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fast_bill ka i j :=
 scaled (PK ka) (fastR ka i j)+fastE (PK ka)-psiE0f (PK ka).
Lemma fast_bill_eq ka i j : (3<=ka)%nat -> fast_bill ka i j=billM ka i j.
Proof.
 intro K. assert (A:RegA (PK ka)) by exact (regA_PL ka 0 K).
 unfold fast_bill,billM,lin3e212_merge.debit.
 rewrite scaled_eq,fastR_eq,fastE_eq,PEf_eq,psiE0f_eq by assumption.
 replace (PEof (PK ka)) with (2*S (PK ka)+2)%nat by (unfold PEof;lia). reflexivity.
Qed.
Definition fast_after ka j d h f :=
 Z.to_N (fastW ka j d h f-fast_bill ka (h+2) (2+S f)-8).
Lemma gap_subtract w b k : 4=Z.of_nat k ->
 Z.to_N (Z.of_nat w-b-8) = N.of_nat (Z.to_nat (-(b+4-Z.of_nat w))-k).
Proof. lia. Qed.
Theorem after_eq ka j d h f : (3<=ka)%nat ->
 fast_after ka j d h f = fgap ka h f (placed_at ka j d h f).
Proof.
 intro K. unfold fast_after,fgap,residueM,remain,signedM.
 rewrite fastW_eq,fast_bill_eq by assumption.
 apply gap_subtract. replace (sizeM ka) with (2*S (PK ka)+2)%nat
  by (unfold sizeM,PEof;lia). exact (cOv4_eq _ (regA_PL ka 0 K)).
Qed.
Definition fast_after5 := fast_after 5 1729 430 1737 432.
Lemma gap5_eq : fast_after5 = fgap 5 h5 f5 placed5.
Proof.
 unfold fast_after5. rewrite after_eq by lia.
 unfold placed5,emitted,h5,f5. reflexivity.
Qed.
Lemma frozen_number : gapb fast_after5 3 125588 125589=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
End lin3e335_after.

Module lin3e481_mod.
Import Individual62 lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition adjust w := (p4 w*p4 w-1)/15.
Lemma adjust_ok w : 15*adjust w=p4 w*p4 w-1.
Proof.
 induction w as [|w IH];[reflexivity|].
 unfold adjust at 1. rewrite fourS.
 replace (4*p4 w*(4*p4 w)-1) with ((16*adjust w+1)*15)
   by (replace ((16*adjust w+1)*15) with (16*(15*adjust w)+15) by ring;rewrite IH;ring).
 rewrite Z.div_mul by lia. ring.
Qed.
Lemma drop_term p w a : (w<=p)%nat -> exists k, p4 p*a=p4 w*k.
Proof.
 intro H. exists (p4 (p-w)*a).
 replace (p4 p) with (p4 (w+(p-w))) by (f_equal;lia).
 rewrite p4plus. ring.
Qed.
End lin3e481_mod.

Module lin3e482_bill.
Import lin3e35_kap lin3e220_merge lin3e481_mod lin3e333_return lin3e42_fast lin3e335_money lin3e335_after lin3e93_sweep.
Local Open Scope Z_scope.
Lemma factor4 w q : (w<=q)%nat ->
 exists z, 4^Z.of_nat q=p4 w*z.
Proof.
 intro K. destruct (drop_term _ _ 1 K) as [z Z]. exists z.
 rewrite Z.mul_1_r,p4_eq in Z. assumption.
Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
Lemma bill_part ka i j w :
 (3<=ka)%nat -> (w<=PK ka)%nat ->
 exists z,15*billM ka i j=90*Z.of_nat (PK ka)+104+p4 w*z.
Proof.
 intros K W. rewrite <-fast_bill_eq by exact K.
 unfold fast_bill. rewrite fastE_eq,scaled_eq. unfold PEf,psiE0f. rewrite cKf_eq.
 set (n:=PK ka) in *.
 destruct (factor4 w n W) as [u A].
 destruct (factor4 w (S n) ltac:(lia)) as [v B].
 destruct (factor4 w (2*S n-3) ltac:(unfold n,PK in *;lia)) as [r C].
 pose proof (lin3e17_law.cK_closed n) as F.
 replace (16^Z.of_nat (S n)) with (4^Z.of_nat (S n)*4^Z.of_nat (S n))
   in F by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite B in F. rewrite A,C.
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_succ.
 change (Z.of_nat 2) with 2.
 exists (15*(128*u*fastR ka i j - 32*u*(KRf n+Cwf n)+2048*r)
      +32*(8*p4 w*v*v-30*v)).
 ring_simplify. ring_simplify in F. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e9_inv.mZ lin3e38_lvl.PL.
End lin3e482_bill.

Module lin3e493_match.
Import Individual62 Znumtheory lin3s7_blk lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e92_wok lin3e493_head lin3e493_slack lin3e36_res
 lin3e83_law lin3e92_crossz lin3e92_inv lin3e492_rem lin3e482_bill lin3e493_digits lin3e35_cst lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma token_low ka i j m q :
 (2<=j)%nat -> (i=m+2*j)%nat -> (5<=m)%nat -> (q<=11)%nat ->
 exists z,Yq ka i j=Z.of_N (coeff j)*p4 (2*m+2)+p4 (S (ka+q))*z.
Proof.
 intros J I M Q. unfold Yq,cqK,lin3e83_law.uK,coeff.
 rewrite p2_pow,N2Z.inj_mul,N2Z.inj_pow,nat_N_Z.
 replace (4*Z.of_nat i-6-8*Z.of_nat (j-2)) with (2*Z.of_nat (2*m+5)) by lia.
 rewrite Z.pow_mul_r by lia. change (2^2) with 4.
 change (Z.of_N 8235072) with 8235072. change (Z.of_N 1021) with 1021.
 rewrite !p4_eq.
 assert (E:4^Z.of_nat (2*m+5)=64*4^Z.of_nat (2*m+2)).
 { change 64 with (4^3). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (A:(4^Z.of_nat (S (ka+q)) | 4^(Z.of_nat ka+Z.of_nat (2*m+5)))) by (apply pow_div92;lia).
 rewrite Z.pow_add_r in A by lia. destruct A as [v V].
 exists (44370*1021^Z.of_nat (j-2)*v).
 rewrite E in V |- *.
 replace (4^Z.of_nat (S (ka+q))*(44370*1021^Z.of_nat (j-2)*v)) with
  (44370*1021^Z.of_nat (j-2)*(v*4^Z.of_nat (S (ka+q)))) by ring.
 rewrite <-V. ring.
Qed.
Lemma amount_low ka w : (3<=ka)%nat -> (2*w<=P0K ka)%nat ->
 exists z,15*(AP (PK ka)+1)=75-690*p4 ka+p4 w*z.
Proof.
 intros K W. destruct (factor4 w (S (PK ka)) ltac:(unfold PK;lia)) as [z E].
 pose proof (pow4_L (PK ka)) as L. rewrite E in L.
 rewrite AP_K by exact K. pose proof (PZ ka K). pose proof (lK_Z ka ltac:(lia)).
 exists (30*z). rewrite (p4_eq ka). unfold PK in *. lia.
Qed.
Lemma cancel15 h x y z : 15*(x-y)=z*mZ h -> y mod mZ h=x mod mZ h.
Proof.
 intro H. apply div_mod_eq;[apply mZ_pos| |apply Z.mod_mod;pose proof (mZ_pos h);lia].
 rewrite (Z.mod_eq x (mZ h) ltac:(pose proof (mZ_pos h);lia)).
 replace (y-(x-mZ h*(x/mZ h))) with (-(x-y)+(x/mZ h)*mZ h) by ring.
 apply Z.divide_add_r;[apply Z.divide_opp_r|apply Z.divide_factor_r].
 apply (Gauss _ 3);[|apply mZ_rp3]. apply (Gauss _ 5);[|apply mZ_rp5].
 exists z. lia.
Qed.
Theorem low_digits ka i j d q p m :
 (2<=j)%nat -> (i=m+2*j)%nat -> (5<=m)%nat -> (ka=d+2*m)%nat ->
 prefix_ok j d q p ->
 let h:=(ka+q)%nat in
 remT ka i j mod mZ h=(AP (PK ka)+1-Z.of_N (Tv (digit p m))) mod mZ h.
Proof.
 intros J I M D F h. assert (K:(3<=ka)%nat) by lia. pose proof (proj1 F) as Q.
 assert (W:(2*S h<=P0K ka)%nat).
 { pose proof (pK_big ka ltac:(lia)). unfold pK,h in *. lia. }
 destruct (amount_low ka (S h) K W) as [z A].
 destruct (rem_digits ka i j (S h) K W J ltac:(unfold expOK;lia)) as [b B].
 destruct (token_low ka i j m q J I M ltac:(lia)) as [a T].
 destruct (word_value ka j d q p m F ltac:(lia)) as [c C].
 fold h in T,C. rewrite (p4_eq (S h)) in A,B,T. fold (mZ h) in A,B,T.
 apply (cancel15 _ _ _ (z+c-b+a)). ring_simplify. lia.
Qed.
End lin3e493_match.

Module lin3e493_window.
Import Individual62 lin3s7_blk lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_cst lin3e35_hcr lin3e92_wok lin3e28_merge lin3e493_head lin3e493_tail
 lin3e493_slack lin3e92_inv lin3e493_match lin3e493_accept lin3e493_word lin3e493_test lin3e485_value.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma merge_residue ka i j d q p m :
 prefix_ok j d q p -> (2<=j)%nat -> (i=m+2*j)%nat ->
 (10<=ka)%nat -> (5<=m)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+q)%nat in let P:=PK ka in
 let M:=4^Z.of_nat (S (S h)) in
 Z.to_N ((12*Z.of_nat P+16+4*(remT ka i j mod mZ h)) mod M)=
 (4^N.of_nat (S (S h))-Tv (winX p m))%N.
Proof.
 intros F J I K B D h P M. pose proof (proj1 F) as Q.
 pose proof (low_digits ka i j d q p m J I B (eq_sym D) F) as R. cbv zeta in R. fold h P in R.
 assert (E:M=4*mZ h) by (unfold M,mZ;rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia;reflexivity).
 pose proof (mZ_pos h).
 assert (L:length (winX p m)=S h) by (unfold winX,h;rewrite (plen _ _ _ _ _ _ F);cbn [length];(clear - D H P Q h;lia)).
 pose proof (proj1 (win_top _ _ _ (proj1 (proj2 (proj2 (proj2 F)))) L)) as U.
 pose proof (proj1 (win_values p m)) as W.
 assert (V:0<Z.of_N (Tv (winX p m))<M).
 { apply (f_equal Z.of_N) in W. rewrite !N2Z.inj_add,!N2Z.inj_mul in W.
   apply N2Z.inj_le in U. rewrite N2Z.inj_add,!radix in U.
   pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S h)) ltac:(clear - H P h;lia) ltac:(clear - H P h;lia)). unfold M. lia. }
 apply N2Z.inj. rewrite Z2N.id by (apply Z.mod_pos_bound;lia).
 rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite radix;(clear - E H M P R U W h;lia)). rewrite radix. fold M.
 rewrite R,E,<- (Z.mul_mod_distr_l _ _ 4) by (clear - H P h;lia). rewrite Zplus_mod_idemp_r. rewrite <-E.
 pose proof (AP_K ka ltac:(lia)) as A. fold P in A.
 pose proof (pow4_L P) as Y.
 assert (G:(M | 4^Z.of_nat (S P))).
 { unfold M. apply pow_div92. unfold P,PK,P0K,lK,h. pose proof (LpN_lin (ka-1)). lia. }
 destruct G as [a G]. apply (f_equal Z.of_N) in W.
 rewrite !N2Z.inj_add,!N2Z.inj_mul in W.
 change (Z.of_N (Tv (winX p m))=4*Z.of_N (Tv (digit p m))+28) in W.
 replace (12*Z.of_nat P+16+4*(AP P+1-Z.of_N (Tv (digit p m)))) with
   (M-Z.of_N (Tv (winX p m))+(8*a-1)*M) by (ring_simplify;(clear - A E G H M P W Y h;lia)).
 rewrite Z.mod_add by lia. apply Z.mod_small. clear - H M P V h;lia.
Qed.
Theorem low_windows ka i j :
 (2<=j)%nat -> small_test j=true ->
 (2*j+5<=i)%nat -> (2*i<=ka+4*j)%nat ->
 exists q, (7<=q<=11)%nat /\
 let h:=(ka+q)%nat in let P:=PK ka in
 Wok P h (remT ka i j mod mZ h)=true /\
 mwin true P (ka+4) h (Z.to_N ((12*Z.of_nat P+16+4*(remT ka i j mod mZ h))
   mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros J T I H. set (m:=(i-2*j)%nat). set (d:=(ka-2*m)%nat).
 assert (E:(i=m+2*j)%nat) by (unfold m;lia).
 assert (D:(d+2*m=ka)%nat) by (unfold d;lia).
 destruct (widths j d T) as (q & p & F). exists q. split;[exact (proj1 F)|].
 cbv zeta. split.
 - rewrite (low_digits ka i j d q p m J E ltac:(lia) (eq_sym D) F).
   exact (prefix_accept ka j d q p m F ltac:(lia) ltac:(lia) D).
 - rewrite (merge_residue ka i j d q p m F J E ltac:(lia) ltac:(lia) D).
   exact (shared_test ka j d q p m F ltac:(lia) ltac:(lia) D).
Qed.
End lin3e493_window.

Module lin3e493_land.
Import lin3e35_kap lin3e115_entry lin3e92_crossz lin3e83_law lin3e92_inv lin3e9_unit lin3e9_inv lin3e35_wok lin3e493_head lin3e493_window
 lin3e492_prices.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma early_data ka i j :
 (6<=ka)%nat -> (2<=j)%nat -> (2*j+5<=i<=12*ka)%nat ->
 KR (PK ka)+6-3*remT ka i j=tokJ ka i j /\
 RangeZ (PK ka) (remT ka i j) /\ capK ka<=tokJ ka i j /\ bandR ka i j=true.
Proof.
 intros K J I. assert (H:(3<=ka)%nat) by lia.
 assert (E:expOK i j) by (unfold expOK;lia).
 destruct (linear_price ka i j K J (proj2 I) E) as [C B].
 pose proof (tok_div3 ka H i j J E). split;[lia|].
 exact (conj (remT_range ka H i j J E C) (conj C B)).
Qed.
Lemma enough_exponent ka i j : (2<=j)%nat -> (ka+4*j<2*i)%nat -> valOKh ka i j.
Proof. unfold valOKh,hK. destruct (Nat.odd ka);lia. Qed.
Theorem early_land ka i j :
 (6<=ka)%nat -> (2<=j)%nat -> small_test j=true ->
 (2*j+5<=i<=12*ka)%nat -> LandP (PK ka) (Z.to_N (remT ka i j)).
Proof.
 intros K J T I. destruct (early_data ka i j K J I) as (E & R & C & B).
 destruct (le_dec (2*i) (ka+4*j)) as [D|D].
 - destruct (low_windows ka i j J T (proj1 I) D) as (q & _ & W & _).
   assert (L:0<=remT ka i j) by (destruct R;lia).
   apply (Wok_land _ _ _ _ W);rewrite Z2N.id by exact L;[reflexivity|exact R].
 - exact (proj2 (land_tok ka ltac:(lia) i j _ J
    (valOKh_valOK ka ltac:(lia) i j (enough_exponent ka i j J ltac:(lia))) C E)).
Qed.
End lin3e493_land.
