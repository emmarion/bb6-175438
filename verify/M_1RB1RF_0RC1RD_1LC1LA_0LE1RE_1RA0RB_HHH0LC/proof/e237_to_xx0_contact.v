(* 47 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e112_to_e216_room e12_to_e12_place e15_to_e17_bval e206_to_e482_bill
 e210_to_e690_price e221_to_e308_gate e225_to_e226_exit e27_to_e38_up e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor
 e39_to_w48_pow e40_to_e273_merge e424_to_e580_sound e516_to_e581_gate e83_to_e105_model e89_to_e493_accept e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e309_rate lin3e309_normalize.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e257_budget.
Import lin3r_round lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e27_merge lin3e41_tow lin3e34_tr lin3e227_upper lin3e257_div lin3e257_gate
 lin3e9_inv.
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
End lin3e257_budget.

Module lin3e257_forget.
Import lin3e257_gate lin3e257_budget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition input := (Z*fields)%type.
Definition moveR d (z:input) : input :=
 (scaleR d (fst z),localNext d (fst z) (snd z)).
Definition atR d j := Nat.iter j (moveR d).
Local Opaque scaleR.
Definition phaseR (v:fields) :=
 match v with
 | (_,_,None,None)=>0 | (_,_,Some _,None)=>1
 | (_,_,None,Some _)=>2 | (_,_,Some _,Some _)=>3 end.
Definition markers (v:fields) := let '(n,_,_,_):=v in n.
Definition added a j := (j+(1-a mod 2))/2.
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

Module lin3e258_scale.
Import lin3e41_tow lin3e9_inv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition fixedClass d :=
 (dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0.
End lin3e258_scale.

Module lin3e258_forecast.
Import lin3e41_tow lin3e257_div lin3e230_cost lin3e257_gate lin3e257_forget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition emit d (z:input) : Z :=
 let '(r,(n,_,a,b)):=z in
 match a,b with
 | Some g,Some gf=>thirdGap (dP d) gf-bill (dP d) (outR d r n) g/15
 | _,_=>0
 end%Z.
Definition forecast d r v := emit d (atR d (3-phaseR v) (r,v)).
Local Opaque bill outR.
End lin3e258_forecast.

Module lin3e261_pay.
Import lin3e41_tow lin3e257_gate lin3e257_budget lin3e257_div.
Local Open Scope Z_scope.
Definition payment d r (v:fields) :=
 let '(n,_,a,_):=v in
 match a with Some g=>token (dP d) (outR d r n) g | None=>0 end.
Local Opaque outR token.
End lin3e261_pay.

Module lin3e276_value.
Import lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e9_unit lin3e16_child lin3e19_cert lin3e20_zone lin3e27_merge lin3e237_value lin3e257_div.
Local Open Scope Z_scope.
Lemma child_account P x g rho m ct s inc :
 let q:=S (Pnx P) in let E:=(2*S P+2)%nat in
 (4100<=g)%N ->
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true ->
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true ->
 childChk (pc3 P) rho (g-4) ct=Some (q,s,4%nat,inc,debc (pc3 P)) ->
 (s<=2*LpN q)%N ->
 15*psi (FO q tE) s=price3 P x g /\
 Z.of_N (6+3*s+(inc+m))=token P x g.
Proof.
 intros q E H O M C T.
 destruct (child_value _ _ _ _ _ _ _ _ _ C T) as (_ & V & I).
 assert (A:E=S (pc3 P)) by (unfold E,pc3;lia).
 rewrite <-A in V,I. rewrite N2Z.inj_sub in V,I by lia.
 change (Z.of_N 4) with 4 in V,I. change (Z.of_nat 4) with 4 in V,I.
 rewrite M,Z.sub_diag,Z.mul_0_r,Z.sub_0_r in V.
 change (15*psi (FO q tE) s=price3 P x g) in V. split;[exact V|].
 pose proof (psiE_cells E rho) as Y. pose proof (psiO_cells q s) as Z0.
 rewrite M in Y. pose proof (proj1 (exact_fees P x g)) as B.
 unfold yield3 in B. lia.
Qed.
End lin3e276_value.

Module lin3e276_enter.
Import lin3e237_value lin3e257_div lin3e35_cst lin3r_rules lin3t_round lin3b1_jump lin3r13_psi lin3e20_zone.
Local Open Scope Z_scope.
Definition measured_child P x g u m :=
 (u<=2*LpN (S (Pnx P)))%N /\
 15*psi (FO (S (Pnx P)) tE) u=price3 P x g /\
 Z.of_N (6+3*u+m)=token P x g.
Local Opaque token price3.
End lin3e276_enter.

Module lin3e274_return.
Import lin3e34_tr lin3e227_room lin3e229_hit lin3e232_psi lin3e237_value lin3e39_sz lin3e42_fast lin3e257_div lin3e16_child lin3e20_zone
 lin3e213_train lin3e214_end lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope.
Lemma price_floor P x g : RegA P ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 15*p4 (S (Pnx P))<=2*price3 P x g.
Proof.
 intros ((J & _) & _) L. unfold hitValue in L.
 exact (psi_lower P _ ltac:(lia) ltac:(rewrite p4_eq;exact L)).
Qed.
Lemma yield_floor P x g : RegA P -> 0<=x ->
 price3 P x g<=yield3 P x g.
Proof.
 intros (R & _ & R') H. unfold yield3.
 pose proof (OGPE_R P R) as T.
 assert (U:0<FF (pc3 P)) by (unfold FF;apply Z.pow_pos_nonneg;lia).
 rewrite Z.mul_add_distr_r,Z.mul_1_l. lia.
Qed.
Lemma next_scale P :
 4096*(p4 P*p4 P)<=p4 (S (Pnx P)).
Proof.
 assert (L:(P+P+6<=S (Pnx P))%nat) by (unfold Pnx;lia).
 pose proof (compare_p4 _ _ L) as V. rewrite !p4plus in V.
 change (p4 6) with 4096 in V. lia.
Qed.
Theorem return_reserve P M x g :
 RegA P -> 4*M<=4^Z.of_nat P -> 0<=x ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 2<=token P x g /\ B0of P M<=token P x g-2.
Proof.
 intros R B H U.
 pose proof (price_floor _ _ _ R U) as T.
 pose proof (yield_floor P x g R H) as V.
 pose proof (proj1 (exact_fees P x g)) as W.
 pose proof (next_scale P) as S0. pose proof (four_pos (S (Pnx P))) as D.
 assert (A:2<=token P x g) by lia. split;[exact A|].
 rewrite <- (Z2N.id (token P x g-2) ltac:(lia)).
 apply large_B0;[exact R|exact B|]. rewrite Z2N.id by lia. lia.
Qed.
End lin3e274_return.

Module lin3e288_reserve.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e27_merge lin3e257_div lin3e229_hit lin3e230_cost lin3e227_upper lin3e34_tr lin3e274_return
 lin3e42_fast lin3e216_room lin3e20_zone lin3m2_ahalf lin3e214_end lin3e213_train lin3e230_tight lin3e9_inv lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition rich P (G:N) := 4096*(p4 P*p4 P)<=Z.of_N G.
Lemma rich_return P x g :
 RegA P -> 0<=x ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 rich P (Z.to_N (token P x g)-2)%N.
Proof.
 intros R H U.
 pose proof (price_floor _ _ _ R U) as T.
 pose proof (yield_floor P x g R H) as V.
 pose proof (proj1 (exact_fees P x g)) as W.
 pose proof (compare_p4 (P+P+7) (S (Pnx P)) ltac:(unfold Pnx;lia)) as D.
 rewrite !p4plus in D. change (p4 7) with 16384 in D.
 assert (0<=p4 P*p4 P) by nia. unfold rich. lia.
Qed.
Definition hold P G a := Z.to_N (gz G+4*a-KR P-tollL P).
Definition save P G a b :=
 let q:=(2*S P+2)%nat in
 Z.to_N (Z.of_N (hold P G a)-4-(128*4^Z.of_nat P*b+PEc (S P) (KR P) true-
   psi (FE q tE) 0)-Z.of_nat (cOv q)).
Lemma save_form P G a b :
 save P G a b=Z.to_N (Z.of_N (hold P G a)-4-MRof P b).
Proof. unfold save,MRof. cbv zeta. f_equal. ring. Qed.
Lemma rich_gap P G a b :
 RegA P -> rich P G -> 0<=a -> 4*b<=4^Z.of_nat P ->
 0<=thirdGap P (save P G a b).
Proof.
 intros D H A U.
 destruct (cost_child P D) as (_ & _ & C).
 pose proof (cost_merge _ _ D U) as M.
 unfold rich in H. rewrite save_form. unfold thirdGap,hold,gz.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) end.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 assert (0<=p4 P*p4 P) by (pose proof (four_pos P);nia). lia.
Qed.
End lin3e288_reserve.

Module lin3e288_class.
Import lin3e41_tow.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma max_width d : LvD d -> 4*dM d<=4^Z.of_nat (dP d).
Proof.
 intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _). lia.
Qed.
End lin3e288_class.

Module lin3e299_loose.
Import lin3e214_end lin3e38_sz lin3e20_zone lin3e227_upper lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition loose P u : lev :=
 ([(6*lin3e0_fastphi.LpF P)%N],Some (Z.to_N (u-tollL P)),None).
Lemma toll_room P : RegSz P -> tollL P+4100<=8*p4 (S P).
Proof.
 intro R. unfold tollL. rewrite UK_R by exact R.
 change (S P) with (1+P)%nat. rewrite p4plus. change (p4 1) with 4.
 rewrite p4_eq. pose proof (L_A _ R). pose proof (A_big _ R). lia.
Qed.
End lin3e299_loose.

Module lin3e259_origin.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e19_cert lin3e27_merge lin3e41_tow lin3e227_upper lin3e237_value lin3e27_law
 lin3e16_child lin3e39_link.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition undoR d r := (r-dkap d)/dlam d.
Definition income d :=
 let P:=dP d in
 EXG (dlam d) (dkap d) (KR P) (tollL P) (128*4^Z.of_nat P)
    (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
    (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)).
Local Opaque KR OGc PEc CD FF.
Definition linkPhi d :=
 let P:=dP d in let q:=(2*S P+2)%nat in
 phiG (dlam d) (dkap d) (KR P) (tollL P) (128*4^Z.of_nat P)
   (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
   (psi (FE q tE) 0) (Z.of_nat (lin3m2_ahalf.cOv q))
   (CD P) (FF (pc3 P)) (phi3 P 0) (final3 P)
   (Z.of_nat (debc (pc3 P))+U16' P).
End lin3e259_origin.

Module lin3e302_pure.
Import lin3b1_jump lin3e27_geo lin3e39_link lin3e39_inst lin3e302_slope lin3e27_law.
Local Open Scope Z_scope.
Definition multiplier l A F := spread l*slope l A F.
Local Opaque lamNext EXG phiG tauG kapN slope spread.
Lemma link_pure l k K U A O E Z0 C D F p J V B Lf x G u :
 let X:=EXG l k K U A O E D F p in let Y:=phiG l k K U A O E Z0 C D F J V B in
 let N:=kapN l k K U O E Z0 C p J V B Lf in
 F=3*Lf+1 ->
 Sh0G l k K U A O E D F p x G -> 15*u=15*G+Y x ->
 lamNext l*vL (lamNext l) N u=multiplier l A F*vL l k x.
Proof.
 intros X Y N T S0 R.
 pose proof (hkapG l k K U A O E Z0 C D F p J V B Lf T) as H.
 unfold Y in R. rewrite phiG_aff in R.
 pose proof (cancel (lamNext l) (tauG l k) G u x (X 0) (X 1-X 0) (Y 0) (Y 1-Y 0) N
    (slope l A F) S0 R H (difference l k K U A O E Z0 C D F p J V B)) as W.
 rewrite shift_const in W. rewrite W. unfold multiplier. ring.
Qed.
Definition factor P l :=
 multiplier l (128*4^Z.of_nat P) (4^Z.of_nat (2*P+5)).
End lin3e302_pure.

Module lin3e237_budget.
(* The budget of a row, for any factor l, offset k and size P: what it is, by what factor the next row's mass is larger, and its range. *)
Import Individual62 lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e16_child lin3e15_ucls lin3e19_cert lin3e20_zone lin3e27_geo lin3e27_law lin3e27_merge
 lin3m2_ahalf lin3e38_sz lin3e39_link lin3e39_inst lin3e39_sz lin3e42_fast lin3e227_upper lin3e237_value lin3e302_slope lin3e302_pure.
Local Open Scope Z_scope.
Definition rowBudget l k P u :=
 (EXG l k (KR P) (tollL P) (128*4^Z.of_nat P) (OGc (S P) (KR P) true) (PEc (S P) (KR P) true) (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)) u+60+
  phiG l k (KR P) (tollL P) (128*4^Z.of_nat P) (OGc (S P) (KR P) true) (PEc (S P) (KR P) true) (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2)))
   (CD P) (FF (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P) (T4G l k u))/15.
Definition rowSlope l a := let m:=muL l in 4*m-128*a*m^2+2048*a^2*(128*a*l*m^3-(128*a+1+4*l)*m^2).
Definition rowLift l a := let m:=muL l in 40+9*m+20*l*m+4*l*m^2+rowSlope l a*spread l.
Lemma third_ff P : FF (pc3 P)=1024*(4^Z.of_nat P*4^Z.of_nat P).
Proof.
 unfold FF,pc3. replace (Z.of_nat (2*P+3+2)) with (5+(Z.of_nat P+Z.of_nat P)) by lia.
 rewrite !Z.pow_add_r by lia. reflexivity.
Qed.
Theorem row_budget l k P u : rowBudget l k P u=4+CONL P+10*u+rowLift l (4^Z.of_nat P)*vL l k u.
Proof.
 unfold rowBudget. set (a:=4^Z.of_nat P). set (X:=EXG _ _ _ _ _ _ _ _ _ _). set (F:=phiG _ _ _ _ _ _ _ _ _ _ _ _ _ _).
 assert (D:F (T4G l k u)-F u=15*rowSlope l a*(T4G l k u-u)).
 { unfold F. rewrite third_ff. fold a. unfold phiG,gfG,EBG,Psi15G,g3G,rdG,rcG,rbG,scG,reG,rowSlope. generalize (T4G l k u). intro. ring. }
 assert (N:T4G l k u-u=spread l*vL l k u) by (rewrite <-shift_const,T4G_lam;ring).
 assert (E:X u+F u=15*(CONL P+10*u+(rowLift l a-rowSlope l a*spread l)*vL l k u)).
 { unfold X,F. unfold pc3. rewrite (EXphiG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (FF_LfG P) u).
   unfold SFG,CONL,tollL,phi3,final3,odd3,pc3,rowLift,rdG,rcG,rbG,scG,reG,vL. cbv zeta. unfold muL. ring. }
 rewrite N in D. replace (X u+60+F (T4G l k u)) with ((4+CONL P+10*u+rowLift l a*vL l k u)*15) by lia. apply Z.div_mul. lia.
Qed.
Lemma factor_lift l P : factor P l=spread l*(10+(l-1)*rowLift l (4^Z.of_nat P)).
Proof.
 unfold factor,multiplier. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
 change (Z.of_nat 2) with 2. change (Z.of_nat 5) with 5. rewrite (Z.mul_comm 2),Z.pow_mul_r by lia. change (4^5) with 1024.
 unfold rowLift,rowSlope,slope,spread,lamNext,muL. cbv zeta. ring.
Qed.
Theorem next_mass l k P u : vL (lamNext l) (kapLv l k P) (rowBudget l k P u)=factor P l*vL l k u.
Proof.
 rewrite row_budget,factor_lift. unfold vL at 1. rewrite Z.add_comm,kapLv_form.
 generalize (CONL P) (rowLift l (4^Z.of_nat P)). intros C L. unfold vL,spread. ring.
Qed.
Lemma row_const P : RegA P -> 4+CONL P=18*Z.of_nat P+17-64*4^Z.of_nat P.
Proof.
 intros (R & S0a & T). rewrite (CON_R P R S0a T). lia.
Qed.
End lin3e237_budget.

Module lin3e257_measured.
Import lin3e255_tick.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition lowD ka (_:nat) := root ka.
End lin3e257_measured.

Module lin3e259_trail.
Import lin3e257_gate lin3e259_origin.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition trailAt d r := outR d (undoR d r).
End lin3e259_trail.

Module lin3e259_index.
Import lin3e257_forget.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition markerAt A Q := A-2+(Q+1)/2.
Definition clockAt Q := Q mod 4.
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
End lin3e259_index.

Module lin3e277_balance.
Import lin3e41_tow lin3e237_value lin3e257_div lin3e257_gate lin3e230_cost lin3b1_jump lin3e9_unit lin3e16_turn lin3e20_zone lin3e276_enter
 lin3e258_forecast.
Local Open Scope Z_scope.
Lemma measured_bill P x g s m :
 measured_child P x g s m ->
 Z.of_N (bOf (S (Pnx P)) s)=bill P x g/15.
Proof.
 intros (H & E & _).
 rewrite (bOf_psi _ _ H).
 pose proof (proj2 (exact_fees P x g)) as T.
 unfold bill,phi3,final3 in T |- *.
 assert (Q:odd3 P=S (Pnx P)) by (unfold Pnx,odd3,pc3;lia).
 rewrite Q in T |- *. lia.
Qed.
Local Opaque outR bill thirdGap.
Lemma child_arrival d r j G g gf u m :
 let P:=dP d in let q:=S (Pnx P) in
 0<=thirdGap P gf ->
 measured_child P (outR d r j) g u m ->
 (u<=2*LpN q)%N /\
 Z.of_N (Z.to_N (thirdGap P gf))-Z.of_N (bOf q u)=
    forecast d r (j,G,Some g,Some gf).
Proof.
 intros P q L H. split;[exact (proj1 H)|].
 unfold q. rewrite Z2N.id by exact L. rewrite (measured_bill _ _ _ _ _ H).
 reflexivity.
Qed.
End lin3e277_balance.

Module lin3e577_tick.
Import lin3e30_carry.
Local Open Scope Z_scope.
Definition goesUp P r z w := forall X, AscV P X r z (Z.to_N X) w.
End lin3e577_tick.

Module lin3e525_tick.
Export lin3e577_tick.
Import lin3r_round lin3e230_enter lin3e9_inv lin3e9_ret lin3s3_ret lin3b1_jump lin3e17_valb lin3e20_asc lin3e30_lv2 lin3e40_cross lin3e229_hit lin3e276_value
 lin3e277_balance lin3e20_zone lin3e27_law lin3e30_carry lin3e34_tr lin3e503_direct lin3e525_pass lin3e525_raw lin3e41_tow lin3e41_cyc lin3e257_div
 lin3e257_gate lin3e227_upper lin3e230_cost lin3e30_e2c lin3e35_cst lin3e36_deb.
Local Open Scope Z_scope.
Definition lastPaid P r rs := last (newL P r rs) 0.
Definition budgeted d r rs :=
 LvD d /\ (4<=dP d)%nat /\
 tested (dcl d) (dP d) (dlo d) (dM d) r rs.
Definition sixGap P := (6*lin3e0_fastphi.LpF P)%N.
Definition readyGap d s := lin3e34_tr.GI (dP d) (dM d) s.
Definition further P x g gf := thirdGap P gf-bill P x g/15.
Definition afterCarry P r rs g : lst :=
 (removelast (newL P r rs),(Z.to_N (token P (lastPaid P r rs) g)-2)%N,None,None).
Lemma rise_top P r :
 (1<=P)%nat -> 0<=r -> 0<=r-tollL P ->
 goesUp P r [] [([sixGap P],Some (Z.to_N (r-tollL P)),None)].
Proof. intros H R U X. exact (ascV_nil P X r H U R). Qed.
Import lin3t_round lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e11_inv lin3e27_merge lin3e15_ucls.
Section Rise.
Variable d:ldat.
Local Notation P := (dP d).
Local Notation M := (dM d).
Local Notation cl := (dcl d).
Local Notation lo := (dlo d).
Let q := S P.
Let PE := (2*q+2)%nat.
Let A := 128*4^Z.of_nat P.
Let K := KR P.
Let UKv := lin3d25_window.UoN P+lin3s6_kd.KdC P.
Let OG := OGc q K true.
Let PEv := PEc q K true.
Let MR := MRof P M.
Lemma rise_place r rs Gx ob z :
 budgeted d r rs -> readyGap d (rs,Gx,None,ob) ->
 goesUp P r (lvOf P (rs,Gx,None,ob)::z) (lvOf P (plS P r rs Gx ob)::z) /\
 readyGap d (plS P r rs Gx ob).
Proof.
  intros (D & P4 & HC) HG. unfold readyGap in HG.
  destruct D as (_ & _ & (Hok & Hrun & He) & Hlo0 & _ & Hgap & _ & _ & _ & _ & _ & _ & HKU & HUK & _).
  fold K UKv in HKU,HUK. assert (He4:(ue cl<=4096)%N) by lia.
  assert (HGx:K+UKv+4104<=Z.of_N Gx).
  { cbn [GI] in HG. destruct ob;[exact HG|]. unfold B0of in HG. fold K UKv MR in HG.
    revert HG. generalize (MR+4),K,UKv. clear. intros. lia. }
  pose proof (tested_cross cl P lo M r rs Gx P4 Hlo0 Hgap HC
    ltac:(clear - HGx HKU; lia)) as Pass.
  unfold readyGap,plS. set (l:=newL P r rs).
  assert (HP1:(1<=P)%nat) by lia.
  destruct Pass as (C1 & _ & _ & C7 & C8 & C9).
  fold l in C7,C8,C9. fold K in C8,C9.
  assert (Hl0 : 0 <= last l 0) by (clear - C7 Hlo0; lia).
  assert (Hre : 0 <= gz Gx + 4 * last l 0 - K - UKv) by (unfold gz; clear - HGx Hl0; lia).
  split.
  - intro X. pose proof (ascV_placeG cl P X r (gapsOf P rs ++ [Gx]) ob z Hok Hrun He4 HP1 C1) as HA. cbv zeta in HA.
    fold K in HA. rewrite C8, C9 in HA. rewrite <- (KR_KU P HP1) in HA. fold K UKv in HA.
    exact (HA ltac:(clear - Hre HUK; lia) Hre).
  - cbn [lin3e34_tr.GI].
    destruct ob as [gf|]; (split; [reflexivity|]).
    + rewrite <- (Z2N.id _ Hre) in Hre. unfold gz in *. clear - HGx Hl0. lia.
    + cbn [lin3e34_tr.GI] in HG. unfold B0of in HG. fold K UKv MR in HG. unfold gz. fold MR. revert HG. generalize (MR + 4). clear - Hl0. intros. lia.
Qed.
Lemma rise_merge r rs g z :
 budgeted d r rs -> readyGap d (rs,sixGap P,Some g,None) ->
 merge_test P (dD0 d) (lastPaid P r rs) ->
 goesUp P r (lvOf P (rs,sixGap P,Some g,None)::z) (lvOf P (mgS P r rs g)::z) /\
 readyGap d (mgS P r rs g).
Proof.
  intros (D & HP & HC) HG HM.
  destruct (var_merged r rs D HP HC HM) as [Pass C6].
  destruct D as (_ & _ & _ & Hlo0 & _ & _ & _ & _ & _ & _ & _ & HOG & HKU & _).
  fold K UKv in HOG,HKU. fold q OG in HOG.
  unfold readyGap in *. unfold mgS. set (l:=newL P r rs). set (rl:=last l 0).
  cbn [GI] in HG. destruct HG as (_ & Hg & Hroom).
  pose proof Pass as (_ & C4 & _ & C7 & _).
  fold l in C4,C7. fold K in C4,C6. fold rl in C7.
  assert (Hl0 : 0 <= rl) by (clear - C7 Hlo0; lia).
  assert (HA0:0<=A) by (unfold A;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
  assert (HArl : A * rl <= A * M) by (apply Z.mul_le_mono_nonneg_l; [exact HA0|exact (proj2 C7)]).
  assert (HArl0 : 0 <= A * rl) by (apply Z.mul_nonneg_nonneg; assumption).
  assert (B2 : 0 <= (A + 1) * rl + OG) by (clear - HArl0 Hl0 HOG HKU; lia).
  assert (B3 : A * rl + PEv - psi (FE PE tE) 0 + Z.of_nat (cOv PE) <= Z.of_N g - 4).
  { fold MR in Hroom. revert Hroom HArl. unfold MR, MRof. fold A q K PE PEv. generalize (A * rl), (A * M), (psi (FE PE tE) 0), (cOv PE), PEv. clear. intros. lia. }
  split.
  - intros X s n G S0 EX EG.
    destruct (C6 s n G S0 ltac:(clear - EG;lia)) as (Bs & a & b & rho & m & Path & Merge & O & V & Lbl).
    rewrite C4,EX in Lbl.
    replace (2*S P+2)%nat with (PEof P) in Merge by (unfold PEof;lia).
    exact (row_merge P K s n G X rl _ _ g z _ _ _ _ _ _ ltac:(clear - HP;lia)
      Path (raw_merge _ _ _ _ _ _ Merge) Hg B3 O V Lbl).
  - cbn [GI]. fold A K q OG. rewrite (Z2N.id _ B2). clear - HArl0 Hl0 HOG. lia.
Qed.
End Rise.
End lin3e525_tick.

Module lin3e526_scan.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e11_inv lin3e17_val lin3e17_valb lin3e20_asc lin3e27_merge lin3e34_tr lin3e503_direct lin3e41_tow
 lin3e257_gate lin3e525_tick lin3e276_trail.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque OGc PEc psi outR KR.
Definition scanned d r rs := budgeted d r rs /\
 merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs) /\
 lastPaid (dP d) r rs=outR d r (length rs).
Lemma scan_labels d r rs s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in
 let x:=last (newL P r rs) 0 in let E:=(2*S P+2)%nat in
 scanned d r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b h rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b h /\
 mergeB (S P) a b h (dtsN P)=Some (E,rho,m) /\
 left_labels P rs r s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true.
Proof.
 intros P L x E ((D & K4 & Paid) & M & _) S0 R.
 destruct (lin3e525_raw.var_merged r rs D K4 Paid M) as [(_ & Q & _) V].
 destruct (V s n G S0 R) as (Bs & a & b & rho & m & Y & O & I0 & A & Z1).
 rewrite Q in Z1.
 exists Bs,a,b. eexists. exists rho,m.
 exact (conj Y (conj O (conj Z1 (conj I0 A)))).
Qed.
End lin3e526_scan.

Module lin3e276_stop.
Import lin3e20_zone lin3e229_hit lin3e230_cost lin3e237_value lin3e233_middle lin3e276_enter lin3e232_high lin3e38_lvk lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope.
Definition short_input P x g gf :=
 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2) /\
 2*thirdGap P gf<p4 (S (Pnx P)).
Lemma measured_short P x g gf s m :
 (5<=P)%nat -> short_input P x g gf ->
 0<=hitValue P x (Z.of_N g) -> 0<=thirdGap P gf ->
 measured_child P x g s m ->
 let q:=S (Pnx P) in let G:=Z.to_N (thirdGap P gf) in
 middle q (atOdd q s G).
Proof.
 intros J (D & W) C U (_ & E & _) q G.
 unfold price3,pc3 in E.
 pose proof (high_region P _ J D) as T.
 pose proof (high_ceiling P _ C) as V.
 rewrite <- E in T,V. fold q in T,V,W,E.
 assert (Q:(5<=q)%nat) by (unfold q,Pnx;lia).
 pose proof (lin3e38_lvk.p4_lin q Q) as X. rewrite <-p4_eq in X.
 unfold middle,atOdd,G. rewrite Z2N.id by lia. rewrite fourS.
 clear - T V W Q X U. lia.
Qed.
End lin3e276_stop.

Module lin3e526_child.
Import lin3t_round lin3m3_child lin3r13_psi lin3e19_cert lin3e27_merge lin3e11_inv lin3e41_tow lin3e257_gate lin3e229_hit lin3e230_enter lin3e237_value
 lin3e525_tick lin3e276_trail lin3e276_value lin3e276_enter lin3e526_scan lin3e273_merge lin3e35_cst lin3e30_e2c lin3e230_cost lin3r_rules
 lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv lin3e20_asc lin3e20_zone lin3e27_law lin3e34_tr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque thirdGap KR lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi outR hitValue.
Definition childReady (n:nat) (Y:Z) :=
 forall P rho g, n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
(* the child of a row, from its labels, the merge and the account *)
Definition childOf P x g gf Gs (L:N->N->list N->Prop) s n Y := exists Bs u m, L s n Bs /\ ge2 Bs /\ measured_child P x g u m /\
 forall l Rt, upAt P l s n Y (denZ P [(Gs,Some g,Some gf)] Rt) -[tm]->+ upAt (Pnx P) (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Lemma child_from P x g gf Gs L s n Y Bs a b h rho m : (2<=P)%nat ->
 childReady (2*S P+2) (hitValue P x (Z.of_N g)) -> (4100<=g)%N -> 0<=thirdGap P gf ->
 Crosses P s n Y Gs Bs a b h -> merges P a b h rho m -> L s n Bs ->
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true ->
 psi (FE (2*S P+2) tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true ->
 childOf P x g gf Gs L s n Y.
Proof.
 intros HP W Hg U X M Z0 O Q.
 pose proof (proj1 M) as I. replace (PEof P) with (2*S P+2)%nat in I by (unfold PEof;lia).
 assert (J:(2*S P+2)%nat=S (pc3 P)) by (unfold pc3;lia).
 destruct (W (pc3 P) rho (g-4)%N J ltac:(unfold pc3;lia) I ltac:(clear - Hg;lia)
    ltac:(rewrite Q,N2Z.inj_sub by lia;reflexivity)) as (ct & u & inc & HC & T).
 assert (Z1:(2*pc3 P+3)%nat=S (Pnx P)) by (unfold pc3,Pnx;lia).
 rewrite Z1 in HC,T.
 assert (HU:0<=U16' P) by (rewrite U16'_fast;apply hu16c_gen;lia).
 exists Bs,u,(inc+m)%N.
 refine (conj Z0 (conj (proj1 X) (conj (conj T (child_account P x g rho m ct u inc Hg O Q HC T)) _))).
 exact (enter_child P s n Y _ g gf Bs a b h rho m ct u inc ltac:(clear - HP;lia) X M Hg HC U HU).
Qed.
Lemma scanned_child d r rs G g gf s n Y : let P:=dP d in let x:=outR d r (length rs) in
 scanned d r rs -> readyGap d (rs,G,Some g,Some gf) -> childReady (2*S P+2) (hitValue P x (Z.of_N g)) -> 0<=thirdGap P gf ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 childOf P x g gf (gapsOf P rs++[G]) (left_labels P rs r) s n Y.
Proof.
 intros P x Scan (HG & Hg) W U S0 R. pose proof Scan as ((D & _) & _ & E).
 change (G=(6*lin3e0_fastphi.LpF P)%N) in HG. subst G.
 destruct (scan_labels d r rs s n Y Scan S0 R) as (Bs & a & b & h & rho & m & X & M & Z0 & O & Q).
 change (last (newL P r rs) 0=x) in E. fold P in M,O,Q. rewrite E in O,Q.
 replace (2*S P+2)%nat with (PEof P) in M by (unfold PEof;lia).
 exact (child_from P x g gf _ _ s n Y Bs a b h rho m (proj1 D) W Hg U X (raw_merge _ _ _ _ _ _ M) Z0 O Q).
Qed.
Definition route P x g :=
 let n:=(2*S P+2)%nat in let y:=hitValue P x (Z.of_N g) in
 0<=y /\ 2*y<=5*4^Z.of_nat n /\ childReady n y.
Definition readyRow d r rs G g gf := scanned d r rs /\
 readyGap d (rs,G,Some g,Some gf) /\
 route (dP d) (outR d r (length rs)) g /\ 0<=thirdGap (dP d) gf.
Theorem route_child d r rs G g gf s n Y :
 let row:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=outR d r (length rs) in
 readyRow d r rs G g gf ->
 (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs u m, left_labels P rs r s n Bs /\ ge2 Bs /\
 measured_child P x g u m /\
 forall l Rt, upAt P l s n Y (denZ P [lvOf P row] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) u m (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros row P x (Scan & Gp & (_ & _ & W) & U) S0 R. exact (scanned_child d r rs G g gf s n Y Scan Gp W U S0 R).
Qed.
End lin3e526_child.

Module lin3e281_last.
Import lin3e34_tr lin3e41_tow lin3e257_budget lin3e258_forecast.
Local Open Scope nat_scope.
Fixpoint lastRow (ds:list ldat) (ss:list lst) (r:Z) {struct ds} : option (ldat*lst*Z) :=
 match ds,ss with
 | d::t,((rs,G,Some g,Some gf) as s)::z=>
   match t with []=>match z with []=>Some (d,s,r) | _::_=>None end | _::_=>lastRow t z (forecast d r (brief s)) end
 | _,_=>None
 end.
End lin3e281_last.

Module lin3e536_flow.
Import lin3e20_zone lin3e227_upper lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque p4 tollL.
Definition narrowSeed C r := 4100<=r-tollL C /\ 8*(r-tollL C)<p4 (PEof C).
End lin3e536_flow.

Module lin3e537_cross.
Import lin3b1_jump lin3e9_unit lin3e17_val lin3e17_valb lin3e20_asc lin3e34_tr lin3e223_place lin3e15_ucls lin3e41_tow lin3e20_zone
 lin3e288_class lin3e503_direct lin3e525_pass lin3e525_tick.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition loneAdmission d r := budgeted d r [] /\ merge_test (dP d) (dD0 d) r.
Lemma lone_range d r : loneAdmission d r ->
 dlo d<=r<=dM d /\ 0<=r /\ 4*r<=4^Z.of_nat (dP d).
Proof.
 intros [[K [_ [_ B]]] _].
 change (newL (dP d) r []) with [r] in B. inversion B as [|? ? [R _] _].
 pose proof (max_width d K). pose proof (proj1 (proj2 (proj2 (proj2 K)))). lia.
Qed.
End lin3e537_cross.

Module lin3e304_many.
Import lin3e38_lvl lin3e39_inst lin3e27_geo.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition threshold ka i :=
 let P:=PL ka (S i) in
 let M:=((4^Z.of_nat P-(12*Z.of_nat P+16))/4)%Z in
 vL (lamT i) (kapT ka i) (M+1).
Local Opaque lamT kapT PL vL.
End lin3e304_many.

Module lin3e302_positive.
Import lin3e27_geo lin3e302_slope lin3e302_pure.
Local Open Scope Z_scope.
(* A row contributes two factors of the form w*(a-1)-1, one at
   growth l and one at growth l*mu. Their leading terms have the
   same signs and their low residues are both minus one. *)
Definition adjusted (w a:Z) := w*(a-1)-1.
Definition pairGain (l X:Z) :=
 spread l*adjusted (128*X) l*adjusted (2048*X^2) (l*muL l).
Lemma factor_product P l :
 factor P l=spread l*(muL l^2*pairGain l (4^Z.of_nat P)).
Proof.
 unfold factor,multiplier,pairGain,adjusted.
 replace (4^Z.of_nat (2*P+5)) with (1024*(4^Z.of_nat P)^2).
 2:{ rewrite <-Z.pow_mul_r by lia. change 1024 with (4^5).
     rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 unfold slope,spread,lamNext,muL. ring.
Qed.
Lemma pair_mod l x : exists z,pairGain l x=spread l+z*x.
Proof.
 exists (spread l*(128*(l-1)*adjusted (2048*x^2) (l*muL l)-2048*x*(l*muL l-1))).
 unfold pairGain,adjusted. ring.
Qed.
Lemma spread_mm l : spread l*(l-1)=(l*muL l)*(l*muL l)-1.
Proof. rewrite Z.mul_comm,<-spread_split. unfold lamNext. ring. Qed.
Lemma spread_size l : 2<=l -> 0<=spread l<=32*l^3.
Proof. intro L. unfold spread,muL. nia. Qed.

(* In units of the new width each part of the gain retains at least
   seven eighths of its leading term. Their product retains 49/64,
   which covers the three quarters needed to pay a tie. *)
Lemma gain_band l X : 2<=l -> 1<=X ->
 let m:=l*muL l in let Y:=65536*X^3 in
 3*Y*m^3<=pairGain l X<=4*Y*m^3.
Proof.
 intros L H m Y. assert (M:10<=m) by (unfold m,muL;nia).
 pose proof (spread_mm l) as S. fold m in S.
 assert (A:112*X*(m*m)<=spread l*adjusted (128*X) l<=128*X*(m*m)).
 { unfold adjusted. rewrite Z.mul_sub_distr_l,Z.mul_1_r.
   replace (spread l*(128*X*(l-1))) with (128*X*(m*m-1)) by (rewrite <-S;ring).
   pose proof (proj1 (spread_size _ L)). clearbody m. clear Y. nia. }
 assert (B:1792*X^2*m<=adjusted (2048*X^2) m<=2048*X^2*m).
 { unfold adjusted. assert (P:1<=X^2) by nia. clear - M P.
   set (y:=X^2) in *. clearbody y m. nia. }
 unfold pairGain. fold m.
 assert (P:0<=112*X*(m*m)) by (clear - H M;nia).
 assert (Q:0<=1792*X^2*m) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|lia]).
 pose proof (Z.mul_le_mono_nonneg _ _ _ _ P (proj1 A) Q (proj1 B)).
 pose proof (Z.mul_le_mono_nonneg _ _ _ _ (Z.le_trans _ _ _ P (proj1 A)) (proj2 A)
   (Z.le_trans _ _ _ Q (proj1 B)) (proj2 B)).
 unfold Y. replace (m^3) with (m*m*m) by ring. replace (X^3) with (X*X^2) by ring. lia.
Qed.

(* In units of the new width, the opening multiplier is between
   three and eight. Here mu is the marked multiplier and lamNext is the next plain one. *)
Lemma opening_band P l : 2<=l ->
 let W:=2^16*(4^Z.of_nat P)^3*muL l^3*lamNext l^2 in
 3*W <= factor P l <= 8*W.
Proof.
 intro L. set (X:=4^Z.of_nat P).
 assert (H:1<=X) by (unfold X;apply (Z.pow_le_mono_r 4 0);lia).
 set (m:=l*muL l).
 assert (S:muL l^3*m<=spread l*muL l^2<=2*(muL l^3*m)) by
   (unfold m,spread,muL;clear - L;nia).
 destruct (gain_band l X L H) as [Lo Hi]. fold m in Lo,Hi.
 assert (M:0<=m) by (clear - L;unfold m,muL;nia).
 assert (N:0<=muL l^3*m) by (apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;unfold muL;lia|exact M]).
 rewrite factor_product,Z.mul_assoc. fold X. change (lamNext l) with (m^2).
 assert (D:0<=3*(65536*X^3)*m^3) by (clear - H M L;repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia).
 split.
 - eapply Z.le_trans;[|exact (Z.mul_le_mono_nonneg _ _ _ _ N (proj1 S) D Lo)].
   apply Z.eq_le_incl. ring.
 - eapply Z.le_trans;[exact (Z.mul_le_mono_nonneg _ _ _ _
     (Z.le_trans _ _ _ N (proj1 S)) (proj2 S) (Z.le_trans _ _ _ D Lo) Hi)|].
   apply Z.eq_le_incl. ring.
Qed.
Lemma factor_pos P l : 2<=l -> 0<factor P l.
Proof.
 intro L. eapply Z.lt_le_trans;[|exact (proj1 (opening_band P l L))].
 pose proof (lamNext_ge l L).
 repeat first [apply Z.mul_pos_pos|apply Z.pow_pos_nonneg];unfold muL;lia.
Qed.
End lin3e302_positive.

Module lin3e309_factors.
Export lin3e309_rate.
Import lin3e309_normalize lin3e224_balance lin3e224_class lin3e302_positive lin3e302_slope lin3e27_geo lin3e83_law lin3e134_tok lin3e35_kap lin3e38_sz lin3e38_l1c lin3e223_place lin3e38_k2.
Local Open Scope Z_scope.
Definition base_power ka := 2^pK ka.
Definition root_power ka := 4^Z.of_nat (upperP ka).
Lemma base_four ka : 4^Z.of_nat (PK ka)=16*base_power ka^4.
Proof.
 rewrite lin3e134_tok.pow4_2 by lia. unfold base_power.
 replace (2*Z.of_nat (PK ka)) with (4+pK ka*4) by (unfold PK,pK;lia).
 rewrite Z.pow_add_r,Z.pow_mul_r by (unfold pK;lia). reflexivity.
Qed.
(* The opening uses the same two factors as a row with multiplier
   256. The remaining token polynomial is (20*x+1)*(480*x^2-1). *)
Definition priceGain ka := magnify ka*(17*(5*Bq ka-1)).
Lemma price_factor ka : (3<=ka)%nat ->
 priceGain ka=1021*267911425*pairGain 256 (4^Z.of_nat (PK ka))*
   (17*((20*base_power ka+1)*(480*base_power ka^2-1))).
Proof.
 intro K. unfold priceGain,magnify,upperSlope,Bq,base_power. cbv zeta.
 rewrite (FF_A ka K),!p2_pow,!Z.pow_add_r by (unfold pK;lia).
 rewrite (Z.mul_comm 3 (pK ka)),(Z.mul_comm 2 (pK ka)),!Z.pow_mul_r by (unfold pK;lia).
 unfold pairGain,adjusted,spread,muL. ring.
Qed.
Lemma price_bounds ka : (3<=ka)%nat ->
 cL20*4096*base_power ka^15<=priceGain ka<=cM10*cT10*4096*base_power ka^15.
Proof.
 intro K. rewrite price_factor by exact K. set (x:=base_power ka).
 assert (X:2^64<=x) by (unfold x,base_power;apply Z.pow_le_mono_r;pose proof (lin3e134_tok.p_big ka K);lia).
 set (a:=4^Z.of_nat (PK ka)).
 replace (1021*267911425*pairGain 256 a)
    with (1021*267911425^2*(128*a*255-1)*(2048*a^2*261375-1))
    by (unfold pairGain,adjusted,spread,muL;ring).
 exact (normalized x a X (base_four ka)).
Qed.
End lin3e309_factors.

Module lin3e391_range.
Import lin3e9_unit lin3e38_sz lin3e42_fast lin3e230_cost lin3e230_tight lin3e34_tr lin3e227_upper lin3e9_inv lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma lower_at P y a b :
 RegA P -> 2*(2+3072*(p4 P*p4 P))<=Z.of_nat y ->
 0<=a -> 4*b<=4^Z.of_nat P ->
 Z.of_nat y<=2*thirdGap P (frozen P y a b).
Proof.
 intros H E A D.
 destruct (cost_child _ H) as (_ & _ & C).
 pose proof (cost_merge _ _ H D) as M. unfold MRof in M.
 unfold thirdGap,frozen,gz. cbv zeta.
 set (g:=Z.of_N (N.of_nat (y-2))-4+4*a-KR P-tollL P).
 pose proof (no_loss g) as G. unfold g in G.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) as J end.
 unfold g in *. lia.
Qed.
End lin3e391_range.

Module lin3e549_weight.
Import lin3e41_tow lin3e39_sz lin3e237_value lin3e259_origin lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e19_cert lin3e27_geo lin3e39_link
 lin3e39_inst lin3e27_merge lin3e302_pure lin3e27_law lin3e16_child lin3e227_upper lin3m2_ahalf.
Local Open Scope Z_scope.
Definition nextCore d := T4G (dlam d) (dkap d).
Definition upMass d := vL (lamNext (dlam d)) (kapLv (dlam d) (dkap d) (dP d)).
Local Opaque KR PEc OGc CD.
Lemma pass_mass d x G u :
 2<=dlam d ->
 15*G=income d x+60 ->
 15*u=15*G+linkPhi d (nextCore d x) ->
 upMass d u=factor (dP d) (dlam d)*vL (dlam d) (dkap d) x.
Proof.
 intros D B R. set (l:=dlam d) in *. set (k:=dkap d) in *. set (P:=dP d).
 assert (I:15*(G+2-6)=income d x) by lia.
 pose proof (sh0G_next l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)) x (G+2) I) as E.
 replace (G+2-2) with (G) in E by ring.
 unfold nextCore,linkPhi in R. cbv zeta in R. fold P l k in R.
 pose proof (link_pure l k (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (Z.of_nat (pc3 P)) (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P)
  (Z.of_N (LpN (2*P+4))) (T4G l k x) (G) u (FF_LfG P) E R) as H.
 rewrite vL_T4G in H.
 apply (Z.mul_reg_l _ _ (lamNext l));[pose proof (lamNext_ge l D);lia|].
 rewrite (Z.mul_comm (factor _ _)),Z.mul_assoc.
 rewrite (Z.mul_comm (_ * _) (factor _ _)).
 unfold factor,upMass. fold P l k. replace (2*P+5)%nat with (pc3 P+2)%nat by (unfold pc3;lia).
 exact H.
Qed.
End lin3e549_weight.

Module lin3e534_land.
Import lin3e259_index.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma markers_four u :
 markerAt 2 (4*u)= (2*u)%nat /\
 markerAt 2 (4*u+1)= (2*u+1)%nat /\ markerAt 2 (4*u+2)= (2*u+1)%nat /\
 markerAt 2 (4*u+3)= (2*u+2)%nat.
Proof.
 unfold markerAt. change (2-2)%nat with 0%nat. rewrite !Nat.add_0_l.
 repeat split;symmetry;[apply (Nat.div_unique _ _ _ 1)|apply (Nat.div_unique _ _ _ 0)|apply (Nat.div_unique _ _ _ 1)|apply (Nat.div_unique _ _ _ 0)];lia.
Qed.
End lin3e534_land.

Module lin3e437_six.
Import lin3e41_fin.
Local Open Scope nat_scope.
Definition secondD := d3K.
End lin3e437_six.

Module lin3e252_amount.
Import lin3e39_inst lin3e236_deposit lin3e237_budget.
Local Open Scope nat_scope.
Definition budget4 ka u := rowBudget lam3 (kap3K ka) (front3 ka) u.
End lin3e252_amount.

Module lin3e238_range.
Import Individual62 lin3k_phi lin3e15_inst lin3e27_geo lin3e35_hcr lin3e35_kap lin3e37_lean lin3e38_cyc lin3e38_k2 lin3e38_sz lin3e39_inst lin3e39_sz
 lin3e40_l3 lin3e42_fast lin3e223_place lin3e224_guard lin3e302_slope lin3e302_pure lin3e237_budget.
Local Open Scope Z_scope.
Lemma kap_positive ka : (3<=ka)%nat -> 1<=kap2K ka.
Proof.
 intro K.
 pose proof (kap2_form (crK ka) (KKv ka) (UKKv ka) (OGK ka) (PEK ka)
   (psiE0K ka) (cOvK ka) (PczK ka) (psiO0K ka) (uEcQK ka) (ccUK ka) (LfK ka) 0) as H.
 fold (kap2K ka) in H.
 pose proof (compact_con ka K) as F. pose proof (hcr0_K ka K) as R.
 pose proof (regP ka K) as J.
 pose proof (A_big _ J). pose proof (n_A _ J). lia.
Qed.
End lin3e238_range.

Module lin3e274_fee.
Import lin3e19_cert lin3e27_law lin3e34_tr lin3e229_hit lin3e230_cost lin3e237_value lin3e38_sz lin3e39_sz lin3e42_fast lin3e257_div lin3e20_zone
 lin3e213_train lin3e274_return lin3e38_lvk lin3e93_sweep.
Local Open Scope Z_scope.
Lemma bill_lower P x g : RegA P ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 2*p4 (Pnx P)+28*Z.of_nat P+81<=bill P x g/15.
Proof.
 intros R H. pose proof (price_floor P x g R H) as A. rewrite fourS in A.
 pose proof (proj2 (exact_fees P x g)) as B.
 destruct R as (C & _ & D).
 assert (E:phi3 P 0= -(28*Z.of_nat P+77)) by exact (psiO0_R P C D).
 assert (F:final3 P=4) by exact (uEcQ_R P C D).
 unfold bill in B |- *. lia.
Qed.
End lin3e274_fee.

Module lin3e297_saved.
Import lin3e9_unit lin3e230_tight lin3e213_train lin3e214_end lin3e230_cost lin3e227_upper lin3e42_fast lin3e34_tr lin3e288_reserve lin3e297_threshold
 lin3e9_inv lin3e93_sweep.
Local Open Scope Z_scope.
Lemma saved_bounds P G a b :
 RegA P -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 Z.of_N G-4096*p4 (P+P)<=thirdGap P (save P G a b)<=Z.of_N G+4*a.
Proof.
 intros R A B U. destruct (cost_child P R) as (_ & I0 & C).
 pose proof (cost_merge _ _ R U) as M.
 destruct (costs_positive P (proj1 R)) as [K T].
 pose proof (merge_floor _ _ R B) as V.
 pose proof (four_pos (P+P)) as Pos.
 rewrite p4plus in V,Pos |- *.
 rewrite save_form. unfold thirdGap,hold,gz.
 match goal with |- context [Z.of_N (Z.to_N ?z)] => pose proof (no_loss z) end.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 lia.
Qed.
End lin3e297_saved.

Module lin3e297_interval.
Import lin3e213_train lin3e229_hit lin3e38_lvk lin3e39_sz lin3e42_fast lin3e20_zone lin3e237_value lin3e257_div lin3e274_fee lin3e233_middle lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque price3.
Lemma bill_interval P x g :
 RegA P -> 0<=hitValue P x (Z.of_N g) ->
 2*hitValue P x (Z.of_N g)<=5*4^Z.of_nat (2*S P+2) ->
 0<=bill P x g/15<=8*p4 (S (Pnx P)).
Proof.
 intros R L U.
 pose proof (bill_lower _ _ _ R U).
 pose proof (four_pos (Pnx P)). split;[lia|].
 destruct R as [C [_ D]].
 assert (E:phi3 P 0= -(28*Z.of_nat P+77)) by exact (psiO0_R P C D).
 assert (F:final3 P=4) by exact (uEcQ_R P C D).
 pose proof (proj2 (exact_fees P x g)) as B.
 unfold hitValue in L.
 assert (Hi:price3 P x g<=88*p4 (S (Pnx P))) by exact (high_ceiling _ _ L).
 pose proof (lin3e38_lvk.p4_lin (S (Pnx P)) ltac:(unfold Pnx;lia)) as X.
 rewrite <-p4_eq in X. unfold bill in B |- *. unfold Pnx in *. lia.
Qed.
End lin3e297_interval.

Module lin3e272_residue.
Import lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e267_law lin3e229_hit lin3e270_range.
Local Open Scope nat_scope. Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma hit_mod_target P m b c d r T :
 RegSz P -> 0<m -> (exists u,4^Z.of_nat (S P)=u*m) ->
 (exists w, AP P-(r-3)=T+w*m) ->
 b mod m=r -> c mod m=r ->
 hitY P b c d mod m=(5*T+19) mod m.
Proof.
 intros R H [u E] [w W] B C.
 rewrite (lin3e38_sz.AP_R P R) in W. pose proof (pow4_L P) as D.
 rewrite E in D. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (Z.div_mod b m ltac:(lia)) as J.
 pose proof (Z.div_mod c m ltac:(lia)) as L. rewrite B in J. rewrite C in L.
 unfold hitY.
 replace (4^Z.of_nat P*(32+128*(d-b))) with ((8+32*(d-b))*(u*m)) by (rewrite <-E;ring).
 replace ((8+32*(d-b))*(u*m)-15*Z.of_nat P-26-b-4*c) with
   (5*T+19+((8+32*(d-b))*u-10*u+5*w-b/m-4*(c/m))*m).
 - rewrite Z_mod_plus_full. reflexivity.
 - rewrite !Z.mul_sub_distr_r,!Z.mul_add_distr_r.
   rewrite (Z.mul_comm m (b/m)) in J. rewrite (Z.mul_comm m (c/m)) in L.
   rewrite <-!Z.mul_assoc. lia.
Qed.
End lin3e272_residue.

Module lin3e581_paid.
Import lin3e580_sound.
Local Open Scope Z_scope.
Definition accepts P (x:Z) :=
 exists a j t, allGate (2*S P+2) a j t (Z.to_N x mod 4^N.of_nat (S j))=true.
End lin3e581_paid.

Module lin3e582_route.
Import lin3e526_child lin3e229_hit lin3e580_sound lin3e581_paid lin3e93_sweep.
Local Open Scope Z_scope.
Notation childReady := lin3e526_child.childReady.
Notation route := lin3e526_child.route.
Lemma accepted_route P x g :
 let y:=hitValue P x (Z.of_N g) in
 (0<=y /\ 4*y<=p4 (2*S P+2)) -> accepts P y -> route P x g.
Proof.
 intros y [L U] (a & j & t & W). rewrite p4_eq in U.
 assert (H:2*y<=5*4^Z.of_nat (2*S P+2)) by lia.
 split;[exact L|]. split;[exact H|]. intros q rho b E A B C D.
 exact (all_sound q _ rho b y a j t E A B C D L H W).
Qed.
End lin3e582_route.

Module lin3e619_balance.
Import lin3e230_cost lin3e41_tow lin3e537_cross lin3e261_birth lin3e19_cert lin3e27_law lin3e34_tr lin3e41_cyc lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque debc U16' tollL.
Definition savedWord P x u := gBS P x [] (Z.to_N (u-tollL P)).
Definition mergeFee P x :=
 tollL P+4+MRof P x+Z.of_nat (debc (2*P+3))+U16' P.
Lemma mr_mono P x y : x<=y -> MRof P x<=MRof P y.
Proof.
 intro H. assert (A:0<=128*4^Z.of_nat P) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ A H). unfold MRof. lia.
Qed.
Lemma exact_word P x u :
 0<=u-tollL P -> MRof P x+4<=u-tollL P ->
 Z.of_N (savedWord P x u)=u-tollL P-4-MRof P x.
Proof.
 intros B H. unfold savedWord,gBS. rewrite (Z2N.id _ B).
 change (last (newL P x []) 0) with x. unfold MRof in *.
 rewrite Z2N.id by lia. lia.
Qed.
Theorem merge_balance d x u :
 seedRoom d u -> loneAdmission d x ->
 thirdGap (dP d) (savedWord (dP d) x u)=u-mergeFee (dP d) x.
Proof.
 intros [_ B] A. pose proof (mr_mono (dP d) x (dM d) (proj2 (proj1 (lone_range d x A)))).
 unfold thirdGap,mergeFee. rewrite exact_word by lia. lia.
Qed.
End lin3e619_balance.

Module lin3e305_room.
Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e39_sz lin3e41_fin lin3e42_fast lin3e238_range lin3e40_w4 lin3e304_many.
Local Open Scope Z_scope.
Lemma wide_size P : RegSz P -> 2*(12*Z.of_nat P+16)<=4^Z.of_nat P.
Proof.
 intros [H _]. assert (F:forall n, (4<=n)%nat -> 2*(12*Z.of_nat n+16)<=4^Z.of_nat n).
 { intros n L. induction L.
   - change (2*(12*4+16)<=256). lia.
   - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
 apply F. lia.
Qed.
Local Opaque kap2K CONL PL lamT.
Lemma kap_all ka i : (3<=ka)%nat -> 0<=kapT ka i.
Proof.
 intro K. induction i as [|i IH].
 - change (0<=kap2K ka). pose proof (kap_positive ka K). lia.
 - rewrite kapT_S. set (P:=PL ka (S i)). set (l:=lamT i).
   pose proof (regA_PL ka (S i) K) as R. fold P in R.
   pose proof (lin3e237_budget.row_const P R). pose proof (wide_size P (proj1 R)).
   pose proof (kapLv_form l (kapT ka i) P 0) as B.
   assert (L:2<=l) by apply lamT_ge.
   rewrite Z.mul_0_r,Z.add_0_r in B. rewrite B.
   apply Z.mul_nonneg_nonneg.
   + unfold muL. apply Z.mul_nonneg_nonneg;nia.
   + assert (0-4-CONL P>=0) by lia. nia.
Qed.
Definition row_scale ka i := lamT i * 4^Z.of_nat (PL ka (S i)).
Theorem threshold_room ka i : (3<=ka)%nat -> row_scale ka i < 16*threshold ka i.
Proof.
 intro K. pose proof (wide_size _ (proj1 (regA_PL ka (S i) K))) as R.
 pose proof (kap_all ka i K) as C. pose proof (lamT_ge i) as L.
 unfold row_scale,threshold,vL.
 set (x:=4^_) in *.
 assert (0<=x) by lia. nia.
Qed.
End lin3e305_room.

Module lin3e772_rich.
Import Individual62 lin3e9_unit lin3e9_inv lin3e34_tr lin3e42_fast lin3e227_upper lin3e230_cost lin3e230_tight lin3e288_reserve lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR tollL.
Lemma full_paid P x G a :
 RegA P -> rich P G -> 0<=a -> 12*Z.of_nat P+16+4*x<=24*4^Z.of_nat P ->
 MRof P x<=Z.of_N (hold P G a)-4.
Proof.
 intros R H L B.
 pose proof (cost_merge P 0 R ltac:(pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia));lia)) as M.
 unfold rich in H. rewrite p4_eq in H,M.
 assert (Eq:MRof P x=MRof P 0+128*4^Z.of_nat P*x).
 { unfold MRof. ring. }
 rewrite Eq. unfold hold,gz.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 nia.
Qed.
End lin3e772_rich.

Module lin3v12_slot.
Import lin3e230_tight lin3e42_fast lin3e9_unit lin3e227_upper lin3e34_tr lin3e230_cost lin3e9_inv lin3e35_hcr lin3e127_toti lin3e288_reserve
 lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque KR AP.
Lemma large_any P x G a :
 RegA P -> rich P G -> (0<=a)%Z -> (x<=AP P)%Z ->
 (MRof P x<=Z.of_N (hold P G a)-4)%Z.
Proof.
 intros R H L B.
 pose proof (cost_merge P 0 R ltac:(pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia));lia)) as M.
 unfold rich in H. rewrite p4_eq in H,M.
 assert (Eq:(MRof P x=MRof P 0+128*4^Z.of_nat P*x)%Z).
 { unfold MRof. ring. }
 rewrite Eq. unfold hold,gz.
 pose proof (no_loss (Z.of_N G-4+4*a-KR P-tollL P)).
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 rewrite (AP_R P (proj1 R)) in B. pose proof (pow4_L P) as E.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 nia.
Qed.
End lin3v12_slot.

Module lin3e769_ready.
Import lin3e229_hit lin3e582_route.
Local Open Scope nat_scope.
Definition slotReady P x g := childReady (2*S P+2) (hitValue P x (Z.of_N g)).
End lin3e769_ready.

Module lin3xx0_contact.
Lemma t1 k : (3<=k)%nat -> lin3e41_tow.LvD (lin3e257_measured.lowD k 3).
Proof. intro K. exact (lin3e255_tick.root_ok k K). Qed.
End lin3xx0_contact.
