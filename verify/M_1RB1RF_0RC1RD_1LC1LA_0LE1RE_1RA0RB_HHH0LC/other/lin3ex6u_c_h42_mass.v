From L3 Require lin3e257_div lin3e271_full lin3e27_geo lin3e288_reserve lin3e302_pure lin3e34_tr lin3e39_inst lin3e39_link lin3e41_tow lin3e525_tick lin3e549_error lin3e549_fee lin3e549_weight lin3ex6u_c_h42_rect lin3h22_values lin3h24_two lin3h30_ladder lin3h31_core lin3h32_line lin3h40_route lin3h41_mass lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e271_full lin3e34_tr lin3e302_pure lin3e27_geo lin3e525_tick lin3h22_values lin3h24_two lin3e257_div lin3e39_link lin3e549_weight lin3e549_fee lin3e549_error lin3h31_core.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3h31_core lin3e302_pure lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h40_route lin3h41_mass lin3e549_error lin3e549_fee lin3e549_weight lin3h31_core.
Local Open Scope Z_scope.
Section RowRect.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variable U K : nat.
Local Notation P := (dP e).
Local Notation l := (dlam e).
Local Notation kp := (dkap e).
Hypothesis HR : lin3x17_row.rowRect e W x U K.
Lemma mass_valQ c v w : massG e W c v -> massG e W c w -> v=w.
Proof.
 destruct HR as (_ & _ & _ & Hl & _). unfold massG. intros A B. apply (vL_inj l kp v w ltac:(lia)). rewrite A,B. reflexivity.
Qed.
Lemma mass_reQ c v : massG e W c v -> massG e W (muL l*c) (reG l kp v).
Proof. unfold massG. intro A. rewrite vL_reG,A. ring. Qed.
Lemma mass_scQ c v : massG e W c v -> massG e W (l*c) (scG l kp v).
Proof. unfold massG. intro A. rewrite vL_scG,A. ring. Qed.
Theorem quarterQ u rs G :
 let x1:=x (S u) in let x2:=x (S (S u)) in let x3:=x (S (S (S u))) in let x4:=x (S (S (S (S u)))) in
 let rs1:=newL P x1 rs in let a:=lastPaid P x1 rs in
 let rs2:=removelast (newL P x2 rs1) in let b:=lastPaid P x2 rs1 in
 let rs3:=newL P x3 rs2 in let c:=lastPaid P x3 rs2 in
 let g:=train_cost P b c in let d:=lastPaid P x4 rs3 in
 let rs4:=removelast (newL P x4 rs3) in let G4:=(Z.to_N (token P d g)-2)%N in
 let xc:=last rs 0 in
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (S (S (S (S u)))<=U)%nat -> (length rs+2<=K)%nat -> rich P G -> readyGap e (rs,G,None,None) ->
 (a=reG l kp xc /\ b=rbG l kp xc /\ c=rcG l kp xc /\ d=rdG l kp xc /\ last rs4 0=T4G l kp xc) /\
 (okG e a /\ okG e b /\ okG e c /\ okG e d) /\
 massG e W (cfL l u (length rs-1)) xc /\
 fullRoute e x4 rs3 g (save P G a b) /\
 readyGap e (rs3,sixGap P,Some g,Some (save P G a b)) /\
 readyGap e (rs4,G4,None,None) /\ rich P G4 /\
 ladderG e W (S (S (S (S u)))) 0 rs4 /\ length rs4=S (S (length rs)).
Proof.
 intros x1 x2 x3 x4 rs1 a rs2 b rs3 c g d rs4 G4 xc L Hn HU HK Ri G0.
 pose proof HR as (HD & HA & H4 & Hl & HW & Hin & Htest & Hcert).
 assert (L00:0<=dlo e) by (destruct HD as (_ & _ & _ & X & _);exact X).
 destruct (lin3ex6u_c_h42_rect.rect_place e W x U K u rs G None [] HR L ltac:(lia) ltac:(lia) ltac:(lia) G0) as (_ & G1 & L1 & N1 & Ma & Oka).
 fold x1 in G1,L1,N1,Ma,Oka. fold rs1 a in G1,L1,N1,Ma,Oka.
 destruct (lin3ex6u_c_h42_rect.rect_merge e W x U K (S u) rs1 (hold P G a) [] HR L1 ltac:(lia) ltac:(lia) ltac:(lia) G1) as (_ & G2 & L2 & N2 & Mb & Okb).
 fold x2 in G2,L2,N2,Mb,Okb. fold rs2 b in G2,L2,N2,Mb,Okb.
 destruct (lin3ex6u_c_h42_rect.rect_place e W x U K (S (S u)) rs2 (ownOf P b) (Some (keep P (hold P G a) b)) [] HR L2 ltac:(lia) ltac:(lia) ltac:(lia) G2)
   as (_ & G3 & L3 & N3 & Mc & Okc).
 fold x3 in G3,L3,N3,Mc,Okc. fold rs3 c in G3,L3,N3,Mc,Okc.
 rewrite <-(cost_hold P b c),<-(save_keep P G a b) in G3. fold g in G3.
 assert (Ba:0<=a<=dM e) by (destruct Oka as ((X1 & X2) & _);lia).
 assert (O1:cfL l (S (S u)) (length rs1)<=cfL l (S (S (S (S u)))) (length rs3)) by (apply cf_order;lia).
 destruct (lin3ex6u_c_h42_rect.rect_carry e W x U K (S (S (S u))) rs3 G a b c _ _ _ _ HR L3 ltac:(lia) ltac:(lia) ltac:(lia) Ri Mb Mc
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ba O1) as (Fu & _ & _ & _ & G4r & Ri4 & L4 & N4).
 fold x4 in Fu,G4r,Ri4,L4,N4. fold g d rs4 in Fu,G4r,Ri4,L4,N4. fold G4 in G4r,Ri4.
 assert (A4:massG e W (l^Z.of_nat (S (S (S (S u))))) x4) by exact (Hin (S (S (S (S u)))) ltac:(lia)).
 pose proof (paid_massG e W H4 Hl (S (S (S u))) P x4 rs3 ltac:(lia) A4 L3) as Md. fold d in Md.
 assert (Okd:okG e d) by (apply (Htest (S (S (S (S u)))) (length rs3) d ltac:(lia) ltac:(lia) ltac:(lia) Md)).
 assert (Nr:rs<>[]) by (intro Z0;rewrite Z0 in Hn;cbn in Hn;lia).
 pose proof (ladder_lastG e W H4 u rs 0 Nr L) as Mx. fold xc in Mx. change (0+length rs-1)%nat with (length rs-1)%nat in Mx.
 assert (Ea:a=reG l kp xc).
 { apply (mass_valQ _ _ _ Ma). replace (length rs) with (S (length rs-1)) at 1 by lia.
   rewrite cf_mu by lia. exact (mass_reQ _ _ Mx). }
 assert (Eb:b=reG l kp a).
 { apply (mass_valQ _ _ _ Mb). rewrite N1,cf_mu by lia. exact (mass_reQ _ _ Ma). }
 assert (Ec:c=scG l kp b).
 { apply (mass_valQ _ _ _ Mc). rewrite N2,cf_lam by lia. exact (mass_scQ _ _ Mb). }
 assert (Ed:d=reG l kp c).
 { apply (mass_valQ _ _ _ Md). rewrite N3,N2,cf_mu by lia. rewrite N2 in Mc. exact (mass_reQ _ _ Mc). }
 assert (N4':length rs4=S (S (length rs))) by lia.
 assert (Nr4:rs4<>[]) by (intro Z0;rewrite Z0 in N4';cbn in N4';lia).
 pose proof (ladder_lastG e W H4 _ rs4 0 Nr4 L4) as My. rewrite N4' in My.
 assert (Ey:last rs4 0=scG l kp c).
 { apply (mass_valQ _ _ _ My). replace (0+S (S (length rs))-1)%nat with (S (length rs)) by lia.
   rewrite cf_lam by lia. rewrite N2,N1 in Mc. exact (mass_scQ _ _ Mc). }
 split.
 { split;[exact Ea|]. split;[unfold rbG;rewrite <-Ea;exact Eb|].
   assert (Ec2:c=rcG l kp xc).
   { unfold rcG. rewrite <-Ea. apply (vL_inj l kp _ _ ltac:(lia)). rewrite Ec,Eb,vL_scG,!vL_reG,vL_scG.
     generalize (vL l kp a),(muL l). intros. ring. }
   split;[exact Ec2|]. split;[unfold rdG;rewrite <-Ec2;exact Ed|unfold T4G;rewrite <-Ec2;exact Ey]. }
 split;[exact (conj Oka (conj Okb (conj Okc Okd)))|].
 split;[exact Mx|]. split;[exact Fu|]. split;[exact G3|]. split;[exact G4r|]. split;[exact Ri4|]. split;[exact L4|exact N4'].
Qed.
Theorem sentQ u rs G :
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+8<=U)%nat -> (length rs+4<=K)%nat -> rich P G -> readyGap e (rs,G,None,None) ->
 upMass e (cvR e x (S (S (S (S u)))) (crsR e x u rs G) (cGR e x u rs G))=factor P l*(cfL l u (length rs-1)*W) /\
 fullR e x u rs G /\ fullR e x (S (S (S (S u)))) (crsR e x u rs G) (cGR e x u rs G) /\
 ladderG e W (S (S (S (S u)))) 0 (crsR e x u rs G) /\ length (crsR e x u rs G)=S (S (length rs)) /\
 rich P (cGR e x u rs G) /\ readyGap e (crsR e x u rs G,cGR e x u rs G,None,None).
Proof.
 cbv beta iota zeta delta [qrowR crsR cGR cvR fullR].
 intros L Hn HU HK Ri G0.
 pose proof HR as (HD & HA & H4 & Hl & HW & Hin & Htest & Hcert).
 assert (L00:0<=dlo e) by (destruct HD as (_ & _ & _ & X & _);exact X).
 pose proof (quarterQ u rs G) as Q1. cbv zeta in Q1.
 destruct (Q1 L Hn ltac:(lia) ltac:(lia) Ri G0) as ((Ea & Eb & Ec & Ed & Ey) & (Oka & Okb & Okc & Okd) & Mx & Fu & _ & G4r & Ri4 & L4 & N4).
 clear Q1.
 set (xc:=last rs 0) in *.
 set (a:=lastPaid P (x (S u)) rs) in *. set (rs1:=newL P (x (S u)) rs) in *.
 set (b:=lastPaid P (x (S (S u))) rs1) in *. set (rs2:=removelast (newL P (x (S (S u))) rs1)) in *.
 set (c:=lastPaid P (x (S (S (S u)))) rs2) in *. set (rs3:=newL P (x (S (S (S u)))) rs2) in *.
 set (d:=lastPaid P (x (S (S (S (S u))))) rs3) in *. set (rs4:=removelast (newL P (x (S (S (S (S u))))) rs3)) in *.
 set (g:=train_cost P b c) in *. set (G4:=(Z.to_N (token P d g)-2)%N) in *.
 pose proof (quarterQ (S (S (S (S u)))) rs4 G4) as Q2. cbv zeta in Q2.
 destruct (Q2 L4 ltac:(lia) ltac:(lia) ltac:(lia) Ri4 G4r) as ((Ea2 & Eb2 & Ec2 & Ed2 & _) & (Oka2 & Okb2 & Okc2 & Okd2) & _ & Fu2 & _).
 clear Q2.
 set (y:=last rs4 0) in *.
 set (a2:=lastPaid P (x (S (S (S (S (S u)))))) rs4) in *. set (ss1:=newL P (x (S (S (S (S (S u)))))) rs4) in *.
 set (b2:=lastPaid P (x (S (S (S (S (S (S u))))))) ss1) in *. set (ss2:=removelast (newL P (x (S (S (S (S (S (S u))))))) ss1)) in *.
 set (c2:=lastPaid P (x (S (S (S (S (S (S (S u)))))))) ss2) in *. set (ss3:=newL P (x (S (S (S (S (S (S (S u)))))))) ss2) in *.
 set (d2:=lastPaid P (x (S (S (S (S (S (S (S (S u))))))))) ss3) in *.
 split;[|exact (conj Fu (conj Fu2 (conj L4 (conj N4 (conj Ri4 G4r)))))].
 assert (T2:2<=token P d g) by (destruct Fu as (_ & _ & (_ & _ & X & _));exact X).
 assert (EG:Z.of_N G4=fromRow e xc-2).
 { unfold fromRow,trainAt. rewrite <-Eb,<-Ec,<-Ed. fold g. unfold G4. lia. }
 assert (EV:further P d2 (train_cost P b2 c2) (save P G4 a2 b2)=toRow e (nextCore e xc) G4).
 { unfold toRow,trainAt,nextCore. rewrite <-Ey,<-Ea2,<-Eb2,<-Ec2,<-Ed2. reflexivity. }
 assert (CR:cycleReady e xc G4).
 { split;[exact HD|]. split;[exact HA|].
   destruct Oka as ((A1 & A2) & _). destruct Okb as ((B1 & B2) & _). destruct Okc as ((C1 & C2) & _). destruct Okd as ((D1 & D2) & _).
   destruct Oka2 as ((A3 & A4) & _). destruct Okb2 as ((B3 & B4) & _). destruct Okc2 as ((C3 & C4) & _). destruct Okd2 as ((D3 & D4) & _).
   split;[|split].
   - unfold payable4. cbv zeta. rewrite <-Ea,<-Eb,<-Ec,<-Ed. lia.
   - unfold payable4,nextCore. cbv zeta. rewrite <-Ey,<-Ea2,<-Eb2,<-Ec2,<-Ed2. lia.
   - exact Ri4. }
 rewrite EV,(ordinary_mass e xc G4 CR EG). unfold projected. unfold massG in Mx. rewrite Mx. reflexivity.
Qed.
Theorem massQ m : forall u rs G,
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+4*m+8<=U)%nat -> (length rs+2*m+4<=K)%nat -> rich P G -> readyGap e (rs,G,None,None) ->
 upMass e (xinR e x u rs G m)=lamNext l^Z.of_nat m*(factor P l*(cfL l u (length rs-1)*W)).
Proof.
 induction m as [|m IH];intros u rs G L Hn HU HK Ri G0.
 - unfold xinR. cbn [sttR]. rewrite (proj1 (sentQ u rs G L Hn ltac:(lia) ltac:(lia) Ri G0)).
   change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
 - rewrite xinR_S.
   destruct (sentQ u rs G L Hn ltac:(lia) ltac:(lia) Ri G0) as (_ & _ & _ & L4 & N4 & Ri4 & G4r).
   rewrite (IH _ _ _ L4 ltac:(lia) ltac:(lia) ltac:(lia) Ri4 G4r). rewrite N4.
   replace (S (S (length rs))-1)%nat with (S (S (length rs-1))) by lia.
   rewrite (cf_four l u (length rs-1) ltac:(lia)).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   generalize (lamNext l^Z.of_nat m),(cfL l u (length rs-1)),(factor P l),(lamNext l). intros p c f ln. ring.
Qed.
Theorem input_lawQ e' u rs G m :
 dlam e'=lamNext l -> dkap e'=kapLv l kp P ->
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+4*m+8<=U)%nat -> (length rs+2*m+4<=K)%nat -> rich P G -> readyGap e (rs,G,None,None) ->
 massG e' (factor P l*(cfL l u (length rs-1)*W)) (dlam e'^Z.of_nat m) (xinR e x u rs G m).
Proof.
 intros El Ek L Hn HU HK Ri G0. unfold massG. rewrite El,Ek.
 exact (massQ m u rs G L Hn HU HK Ri G0).
Qed.
End RowRect.
