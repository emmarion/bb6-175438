(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope e229_to_e549_four
 e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e290_to_e549_weight
 e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input e38_to_e579_speed e39_to_w08_pow e437_to_e566_core e491_to_e706_join e499_to_e512_hit
 e522_to_e566_weight e547_to_h17_limit e83_to_e89_tokj e89_to_e701_range.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e565_tail.
Import lin3e565_seed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e227_upper.tollL lin3e554_guard.upperValue
 lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Definition thirdLength x := (x-9)/4.
Lemma third_tail x : 9<=x -> thirdDate (thirdLength x)<=x<=thirdDate (thirdLength x)+3.
Proof.
 intro H. unfold thirdDate,thirdLength. pose proof (Nat.div_mod (x-9) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)). lia.
Qed.
End lin3e565_tail.

Module lin3e566_law.
Import lin3e257_exit lin3e530_ledger lin3e41_tow lin3e27_geo lin3e39_inst lin3e302_test lin3e550_gain lin3e550_first lin3e41_fin lin3e437_six
 lin3e554_source lin3e514_deficit lin3e565_seed lin3e549_weight lin3e566_weight lin3e566_core lin3e565_tail lin3e549_second lin3e549_gate
 lin3e304_many lin3e40_w4.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e555_age.ageValue lin3e230_cost.thirdGap
 lin3e257_div.token lin3e257_div.bill lam3 kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
Local Transparent exitR.
Definition thirdBase k := childWeight (upstairs k) lam3 (basePrice k).
Definition thirdPrice k h := lamT 2^Z.of_nat h*thirdBase k.
Definition thirdValue k h := (thirdPrice k h-kapT k 2)/(lamT 2-1).
Lemma third_growth : 2<=lamT 2.
Proof. exact (lamNext_ge _ (proj1 high_scale)). Qed.
Lemma next_scale3 k : lamNext (dlam (secondD k))=lamT 2.
Proof. reflexivity. Qed.
Lemma next_offset3 k : kapLv (dlam (secondD k)) (dkap (secondD k)) (dP (secondD k))=kapT k 2.
Proof. cbn [secondD d3K dlam dkap dP]. exact (eq_sym (kapT_S k 1)). Qed.
Lemma scale3_here k : dlam (secondD k)=lam3.
Proof. exact (eq_sym lam3_T). Qed.
Lemma offset3_here k : dkap (secondD k)=kap3K k.
Proof. exact (eq_sym (kap3K_T k)). Qed.
End lin3e566_law.

Module lin3e567_identify.
Import lin3e257_exit lin3e41_tow lin3e550_first lin3e437_six lin3e554_guard lin3e549_fee lin3e549_weight lin3e549_field lin3e566_stream lin3e566_core
 lin3e565_tail lin3e566_law lin3e252_link lin3e252_cycle lin3e252_amount lin3e236_deposit lin3e259_origin lin3e555_age.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL upperValue ageValue lin3e230_cost.thirdGap lin3e257_div.token
 lin3e257_div.bill lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save budget4
 lin3e39_inst.lamT lin3e39_inst.kapT.
Local Transparent exitR.
Lemma calculated d r h : rowReady d r h ->
 rowSend d r h=
 (income d (rowCore d r h)+60+linkPhi d (nextCore d (rowCore d r h)))/15.
Proof.
 intros (D & R & A & B & H).
 unfold rowSend. rewrite step_core by exact (proj1 (proj2 D)).
 pose proof (restored _ _ H) as T. fold (rowGap d r h) in T.
 pose proof (fromRow_exact _ _ D A) as J.
 pose proof (toRow_exact _ _ _ D R B H) as Y.
 symmetry. apply exact_quotient;[lia|]. lia.
Qed.
Lemma base_core k h :
 coreAt k h=ageValue k (3+2*h) (1+2*h).
Proof.
 unfold coreAt,rowCore,cycleCore. rewrite scale3_here,offset3_here.
 change (upperValue k (4+4*h) (1+2*h)=ageValue k (3+2*h) (1+2*h)).
 rewrite age_at by lia. replace (4+4*h-(1+2*h))%nat with (3+2*h)%nat by lia. reflexivity.
Qed.
Local Transparent budget4.
End lin3e567_identify.

Module lin3e768_test.
Import String lin3e565_seed lin3e565_tail.
Local Open Scope string_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_upper.tollL.
Lemma phase_cases y : 9<=y -> y mod 2=0 ->
 if Nat.eqb (y mod 4) 0 then y=thirdDate (thirdLength y)+3 else y=S (thirdDate (thirdLength y)).
Proof.
 intros H E. pose proof (third_tail y H). unfold thirdDate in *.
 pose proof (Nat.div_mod y 2 ltac:(lia)).
 pose proof (Nat.div_mod y 4 ltac:(lia)). pose proof (Nat.mod_upper_bound y 4 ltac:(lia)).
 destruct (Nat.eqb (y mod 4) 0) eqn:A;[apply Nat.eqb_eq in A|apply Nat.eqb_neq in A];lia.
Qed.
End lin3e768_test.

Module lin3h78_sharp.
Import lin3e309_factors lin3e83_law lin3e35_kap lin3e38_l1c lin3e224_balance lin3e224_class lin3e92_inv lin3e547_product lin3e27_geo lin3e302_slope
 lin3e302_pure lin3e20_zone lin3e223_place lin3e514_deficit lin3e549_second lin3e566_weight lin3e566_law lin3e39_inst lin3e525_plan lin3e227_relay.
Local Open Scope Z_scope.
Lemma cubic_bracket c3 c2 c1 c0 x : 1<=x -> 0<=c2 -> 0<=c1 -> 0<=c0 ->
 (c3-c2-c1)*(x*x*x)<=c3*(x*x*x)-c2*(x*x)-c1*x+c0<=(c3+c0)*(x*x*x).
Proof.
 intros X C2 C1 C0. assert (Y:x<=x*x) by nia. assert (T:x*x<=x*x*x) by nia.
 set (y:=x*x) in *. set (z:=x*x*x) in *.
 assert (A:c2*y<=c2*z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (B:c1*x<=c1*z) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (C:c0*1<=c0*z) by (apply Z.mul_le_mono_nonneg_l;lia).
 lia.
Qed.
Definition C3 l := 262144*((lamNext l-1)*(l*muL l^3-muL l*muL l)).
Definition C2n l := 2048*((lamNext l-1)*((1+4*l)*(muL l*muL l))).
Definition C1n l := 128*((muL l*muL l)*(lamNext l-1)).
Definition C0 l := l*muL l^3+(1+4*l)*(muL l*muL l)+4*muL l*lamNext l.
Definition lowC l := C3 l-C2n l-C1n l.
Definition highC l := C3 l+C0 l.
Definition fLo l := spread l*lowC l.
Definition fHi l := spread l*highC l.
Lemma slope_cubic l x :
 slope l (128*x) (1024*(x*x))=C3 l*(x*x*x)-C2n l*(x*x)-C1n l*x+C0 l.
Proof. unfold slope,C3,C2n,C1n,C0. cbv zeta. generalize (lamNext l) (muL l). intros. ring. Qed.
Lemma slope_bracket l x : 1<=x -> 0<=l -> 0<=muL l -> 1<=lamNext l ->
 lowC l*(x*x*x)<=slope l (128*x) (1024*(x*x))<=highC l*(x*x*x).
Proof.
 intros X L M N. rewrite slope_cubic. unfold lowC,highC.
 assert (Q:0<=muL l*muL l) by (apply Z.mul_nonneg_nonneg;assumption).
 apply cubic_bracket;[exact X| | |].
 - unfold C2n. repeat apply Z.mul_nonneg_nonneg;lia.
 - unfold C1n. repeat apply Z.mul_nonneg_nonneg;lia.
 - unfold C0. assert (0<=muL l^3) by (apply Z.pow_nonneg;exact M).
   assert (0<=l*muL l^3) by (apply Z.mul_nonneg_nonneg;assumption).
   assert (0<=(1+4*l)*(muL l*muL l)) by (apply Z.mul_nonneg_nonneg;lia).
   assert (0<=4*muL l*lamNext l) by (apply Z.mul_nonneg_nonneg;lia). lia.
Qed.
Lemma factor_bracket P l : 0<=l -> 0<=muL l -> 1<=lamNext l -> 0<=spread l ->
 let x:=4^Z.of_nat P in fLo l*(x*x*x)<=factor P l<=fHi l*(x*x*x).
Proof.
 intros L M N S x. unfold factor,multiplier,fLo,fHi.
 assert (E:4^Z.of_nat (2*P+5)=1024*(x*x)).
 { unfold x. replace (Z.of_nat (2*P+5)) with (Z.of_nat P+Z.of_nat P+5) by lia.
   rewrite !Z.pow_add_r by lia. change (4^5) with 1024. ring. }
 rewrite E. fold x.
 assert (X:1<=x) by (unfold x;apply (Z.pow_le_mono_r 4 0);lia).
 destruct (slope_bracket l x X L M N) as [A B].
 rewrite <-(Z.mul_assoc (spread l) (lowC l)),<-(Z.mul_assoc (spread l) (highC l)).
 split;apply Z.mul_le_mono_nonneg_l;assumption.
Qed.
Lemma scale_bracket f flo fhi c v vlo vhi q r :
 0<=flo -> 0<=q -> 0<=c -> 0<=vlo -> 0<=r -> flo*q<=f<=fhi*q -> vlo*r<=v<=vhi*r ->
 (flo*(c*vlo))*(q*r)<=f*(c*v)<=(fhi*(c*vhi))*(q*r).
Proof.
 intros F Q C V R [A B] [D E].
 assert (P1:0<=flo*q) by (apply Z.mul_nonneg_nonneg;assumption).
 assert (P2:0<=vlo*r) by (apply Z.mul_nonneg_nonneg;assumption).
 assert (P3:0<=c*(vlo*r)) by (apply Z.mul_nonneg_nonneg;assumption).
 assert (P4:c*(vlo*r)<=c*v) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (P5:c*v<=c*(vhi*r)) by (apply Z.mul_le_mono_nonneg_l;assumption).
 split.
 - replace ((flo*(c*vlo))*(q*r)) with ((flo*q)*(c*(vlo*r))) by ring.
   apply Z.mul_le_mono_nonneg;assumption.
 - replace ((fhi*(c*vhi))*(q*r)) with ((fhi*q)*(c*(vhi*r))) by ring.
   apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma pow_next P : 4^Z.of_nat (Pnx P)=65536*(4^Z.of_nat P)^4.
Proof.
 unfold Pnx. replace (Z.of_nat (4*P+8)) with (8+Z.of_nat P*4) by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
Qed.
Definition mLo := 267911425*267911425*255*(2*1024*266863875*128-2*1024*1046525-1021*128).
Definition mHi := 267911425*267911425*(255*(2*1024*266863875*128+4)+1).
Lemma magnify_bracket ka : (3<=ka)%nat ->
 let a:=4^Z.of_nat (PK ka) in mLo*(a*a*a)<=magnify ka<=mHi*(a*a*a).
Proof.
 intros K a.
 assert (S:upperSlope ka=2*(1024*(a*a))*(266863875*(128*a)-1046525)-1021*(128*a)+4)
   by (unfold upperSlope;rewrite (lin3e38_l1c.FF_A ka K);reflexivity).
 assert (X:1<=a) by (unfold a;apply (Z.pow_le_mono_r 4 0);lia).
 unfold magnify. rewrite S.
 pose proof (cubic_bracket (2*1024*266863875*128) (2*1024*1046525) (1021*128) 4 a X
   ltac:(lia) ltac:(lia) ltac:(lia)) as B.
 assert (T:1<=a*a*a) by nia.
 unfold mLo,mHi. revert B T. generalize (a*a*a) (a*a). intros z y B T. lia.
Qed.
Lemma bq_bracket ka : 2^9<=base_power ka ->
 let w:=base_power ka in 9600*(w*w*w)<=5*Bq ka-1<=9601*(w*w*w).
Proof.
 unfold Bq,base_power. cbv zeta. rewrite !p2_pow.
 assert (P:0<=pK ka) by (unfold pK;lia).
 rewrite !Z.pow_add_r by lia.
 rewrite (Z.mul_comm 3 (pK ka)),(Z.mul_comm 2 (pK ka)),!Z.pow_mul_r by lia.
 generalize (2^pK ka). intros w H.
 change (2^9) with 512 in H. change (2^7) with 128. change (2^5) with 32. change (2^2) with 4.
 replace (w^3) with (w*w*w) by ring. replace (w^2) with (w*w) by ring.
 assert (A:480*(w*w)<=w*w*w) by nia. assert (B:w<=w*w) by nia. lia.
Qed.
Local Transparent balanceAt.
Lemma start_form ka : (6<=ka)%nat ->
 startMass ka=magnify ka*(17*Yq ka 20 5*(5*Bq ka-1)).
Proof.
 intro H. assert (K:(3<=ka)%nat) by lia.
 assert (F:expOK 20 5) by (unfold expOK;lia).
 unfold startMass. rewrite amount_at. unfold balanceAt.
 change (20+8*0)%nat with 20%nat. change (2+(3+2*0))%nat with 5%nat.
 rewrite factor_balance,(vv_tok ka K 20 5 ltac:(lia) F). reflexivity.
Qed.
Local Opaque balanceAt.
End lin3h78_sharp.

Module lin3exv_law.
(* The recursion of the rows as one factored identity, on numbers only.
     l = growth of a row, m = l (4l-3) (so the next row's growth is m^2), X = 4^P of the row, V = (l-1) x + kap the mass of a value x.
   child_form: the next row's start mass is  m^3 * Sp l * Gr l X * V.  From it, for the value x of a row at (date 4t, marker 2t) and the value x' of the next row at (date t-3, marker 0):
     m^3 * V' = Sp l * Gr l X * V       (exact, `four_exact` in lin3exv_rows)
   and the bounds below say that x'/X' is 4 x/X up to the factor (m-1)(m^2-1)/m^3 = (1-1/m)^2 (1+1/m) and terms of size X^(1/4)/X. *)
Import lin3e27_geo.
Local Open Scope Z_scope.
Definition mm (l:Z) : Z := l*muL l.
Definition Sp (l:Z) : Z := (4*l+1)*(mm l+1).
Definition Gr (l X:Z) : Z := (mm l*mm l-1)*((mm l-1)*(262144*X^3)-2048*(4*l+1)*X^2-128*X)+(mm l+4*l+1+4*l*mm l).
Lemma next_square l : lamNext l=mm l*mm l. Proof. unfold lamNext,mm. ring. Qed.
Lemma sp_unit l : Sp l*(l-1)=mm l*mm l-1. Proof. unfold Sp,mm,muL. ring. Qed.
Lemma four_unit l : (4*l+1)*(l-1)=mm l-1. Proof. unfold mm,muL. ring. Qed.
Lemma factor_form P l : lin3e302_pure.factor P l=Sp l*(muL l^2*Gr l (4^Z.of_nat P)).
Proof.
 unfold lin3e302_pure.factor,lin3e302_pure.multiplier.
 assert (E:4^Z.of_nat (2*P+5)=1024*(4^Z.of_nat P*4^Z.of_nat P)).
 { replace (Z.of_nat (2*P+5)) with (Z.of_nat P+Z.of_nat P+5) by lia. rewrite !Z.pow_add_r by lia. change (4^5) with 1024. ring. }
 rewrite E,lin3h78_sharp.slope_cubic. unfold lin3h78_sharp.C3,lin3h78_sharp.C2n,lin3h78_sharp.C1n,lin3h78_sharp.C0,lin3e302_slope.spread,Sp,Gr.
 rewrite next_square. unfold mm. ring.
Qed.
Theorem child_form P l V : lin3e566_weight.childWeight P l V=mm l^3*(Sp l*Gr l (4^Z.of_nat P)*V).
Proof. unfold lin3e566_weight.childWeight. rewrite factor_form. unfold mm. ring. Qed.
Lemma mm_big l : 2^20<=l -> 2^41<=mm l /\ 3*(l*l)<=mm l<=4*(l*l) /\ 1024*(4*l)<=mm l.
Proof. intro L. change (2^20) with 1048576 in L. change (2^41) with 2199023255552. unfold mm,muL. nia. Qed.
Section Link.
Variables l X E x kp x' kp' E' : Z.
Local Notation m := (mm l).
Hypothesis L : 2^20<=l.
Hypothesis X1 : m<=X.
Hypothesis Kp : 0<=kp<=(l-1)*E.
Hypothesis Kn : 0<=kp'<=(m*m-1)*E'.
Hypothesis Vp : 0<=(l-1)*x+kp.
Hypothesis Law : m^3*((m*m-1)*x'+kp')=Sp l*Gr l X*((l-1)*x+kp).
Lemma m2 : 2<=m. Proof. pose proof (proj1 (mm_big l L)). change (2^41) with 2199023255552 in H. lia. Qed.
Lemma n0 : 0<m*m-1. Proof. pose proof m2. nia. Qed.
Lemma sp0 : 0<Sp l. Proof. pose proof m2. unfold Sp. change (2^20) with 1048576 in L. nia. Qed.
Lemma xe_nn : 0<=x+E.
Proof. change (2^20) with 1048576 in L. assert (H:0<=(l-1)*(x+E)) by lia. clear - H L. nia. Qed.
Lemma gr_up : Gr l X<=(m*m-1)*((m-1)*(262144*X^3)).
Proof.
 pose proof m2 as M. pose proof (mm_big l L) as (_ & _ & B). change (2^20) with 1048576 in L. unfold Gr.
 assert (H:m+4*l+1+4*l*m<=(m*m-1)*(2048*(4*l+1)*X^2)).
 { assert (A:1*1<=X^2) by (replace (X^2) with (X*X) by ring;apply Z.mul_le_mono_nonneg;(clear - B L M X1;lia)).
   apply Z.le_trans with ((m*m-1)*(2048*(4*l+1)*1)).
   - assert (m*m-1>=m) by nia. (clear - B H L M X1; nia).
   - apply Z.mul_le_mono_nonneg_l;[nia|]. apply Z.mul_le_mono_nonneg_l;lia. }
 pose proof n0. assert (0<=(m*m-1)*(128*X)) by (apply Z.mul_nonneg_nonneg;lia).
 rewrite !Z.mul_sub_distr_l. clear - B H H1 L M X1;lia.
Qed.
Lemma gr_low : (m*m-1)*((m-1)*(262144*X^3-4096*X^2))<=Gr l X.
Proof.
 pose proof m2 as M. pose proof (mm_big l L) as (_ & _ & B). pose proof (four_unit l) as F. pose proof n0 as N0. change (2^20) with 1048576 in L. unfold Gr.
 assert (H:2048*(4*l+1)*X^2+128*X<=(m-1)*(4096*X^2)).
 { rewrite <-F. replace (X^2) with (X*X) by ring. assert (A:1*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (0<=X*X) by lia. replace ((4*l+1)*(l-1)*(4096*(X*X))) with ((4*l+1)*(X*X)*(4096*(l-1))) by ring.
   replace (2048*(4*l+1)*(X*X)) with ((4*l+1)*(X*X)*2048) by ring. assert (Q:128*X<=(4*l+1)*(X*X)*128) by (clear - A B F H L M N0 X1;nia).
   apply Z.le_trans with ((4*l+1)*(X*X)*2176);[lia|]. apply Z.mul_le_mono_nonneg_l;[(clear - B F H L M N0 Q X1;nia)|(clear - L M;lia)]. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (m*m-1) ltac:(lia) H) as H2.
 assert (0<=4*l*m) by (apply Z.mul_nonneg_nonneg;lia). rewrite !Z.mul_sub_distr_l,!Z.mul_add_distr_l in *. clear - B F H0 H2 L M X1;lia.
Qed.
(* The upper bound: x' <= 2^18 X^3 (m-1)(m^2-1)/m^3 (x+E) *)
Theorem four_up : m^3*x'<=(m-1)*(m*m-1)*(262144*X^3)*(x+E).
Proof.
 pose proof m2 as M. pose proof n0 as N0. pose proof sp0 as S0. pose proof gr_up as G. pose proof (sp_unit l) as U. change (2^20) with 1048576 in L.
 assert (X3:0<=262144*X^3) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 set (Y:=262144*X^3) in *. clearbody Y.
 pose proof Vp as V0.
 assert (Vu:(l-1)*x+kp<=(l-1)*(x+E)) by lia.
 assert (A:Sp l*Gr l X*((l-1)*x+kp)<=Sp l*((m*m-1)*((m-1)*Y))*((l-1)*(x+E))).
 { apply Z.le_trans with (Sp l*((m*m-1)*((m-1)*Y))*((l-1)*x+kp)).
   - apply Z.mul_le_mono_nonneg_r;[exact V0|]. apply Z.mul_le_mono_nonneg_l;lia.
   - apply Z.mul_le_mono_nonneg_l;[|exact Vu]. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.mul_nonneg_nonneg;[lia|]. apply Z.mul_nonneg_nonneg;lia. }
 replace (Sp l*((m*m-1)*((m-1)*Y))*((l-1)*(x+E))) with (Sp l*(l-1)*((m*m-1)*((m-1)*Y)*(x+E))) in A by ring. rewrite U in A.
 rewrite <-Law in A. assert (P3:0<=m^3) by (apply Z.pow_nonneg;lia).
 assert (B:(m*m-1)*(m^3*x')<=(m*m-1)*((m-1)*(m*m-1)*Y*(x+E))).
 { apply Z.le_trans with (m^3*((m*m-1)*x'+kp')).
   - assert (0<=m^3*kp') by (apply Z.mul_nonneg_nonneg;lia). replace (m^3*((m*m-1)*x'+kp')) with ((m*m-1)*(m^3*x')+m^3*kp') by ring. lia.
   - refine (Z.le_trans _ _ _ A _). apply Z.eq_le_incl. ring. }
 apply Z.mul_le_mono_pos_l in B;[exact B|exact N0].
Qed.
Lemma next_nn : 0<=x'+E'.
Proof.
 pose proof m2 as M. pose proof n0 as N0. pose proof sp0 as S0. pose proof gr_low as G. assert (P3:0<m^3) by (apply Z.pow_pos_nonneg;(clear - M;lia)).
 assert (Y0:0<=262144*X^3-4096*X^2) by (replace (262144*X^3-4096*X^2) with (4096*(X*X)*(64*X-1)) by ring;apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[(clear; lia)|apply Z.mul_nonneg_nonneg;(clear - M X1; lia)]|(clear - M X1; lia)]).
 assert (G0:0<=Gr l X) by (refine (Z.le_trans _ _ _ _ G);apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]).
 assert (A:0<=m^3*((m*m-1)*x'+kp')) by (rewrite Law;apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact Vp]).
 assert (B:0<=(m*m-1)*x'+kp') by (clear - A L Law M X1 Y0;nia). assert (C:0<=(m*m-1)*(x'+E')) by lia. nia.
Qed.
(* The lower bound, same constant *)
Theorem four_low : (m-1)*(m*m-1)*(262144*X^3-4096*X^2)*x<=m^3*(x'+E').
Proof.
 pose proof m2 as M. pose proof n0 as N0. pose proof sp0 as S0. pose proof gr_low as G. pose proof (sp_unit l) as U. change (2^20) with 1048576 in L.
 assert (Y0:0<=262144*X^3-4096*X^2) by (replace (262144*X^3-4096*X^2) with (4096*(X*X)*(64*X-1)) by ring;apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[(clear; lia)|apply Z.mul_nonneg_nonneg;(clear - M X1; lia)]|(clear - M X1; lia)]).
 destruct (Z.lt_ge_cases x 0) as [Neg|Xp].
 { pose proof next_nn as Nn. assert (P3:0<=m^3) by (apply Z.pow_nonneg;lia). apply Z.le_trans with 0;[|apply Z.mul_nonneg_nonneg;assumption].
   assert (0<=(m-1)*(m*m-1)*(262144*X^3-4096*X^2)) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact Y0]). apply Z.mul_nonneg_nonpos;[assumption|lia]. }
 set (Y:=262144*X^3-4096*X^2) in *. clearbody Y.
 assert (G0:0<=(m*m-1)*((m-1)*Y)) by (apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]).
 assert (A:Sp l*((m*m-1)*((m-1)*Y))*((l-1)*x)<=Sp l*Gr l X*((l-1)*x+kp)).
 { apply Z.le_trans with (Sp l*Gr l X*((l-1)*x)).
   - apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|]. apply Z.mul_le_mono_nonneg_l;lia.
   - apply Z.mul_le_mono_nonneg_l;[|lia]. apply Z.mul_nonneg_nonneg;lia. }
 replace (Sp l*((m*m-1)*((m-1)*Y))*((l-1)*x)) with (Sp l*(l-1)*((m*m-1)*((m-1)*Y)*x)) in A by ring. rewrite U,<-Law in A.
 assert (P3:0<=m^3) by (apply Z.pow_nonneg;lia).
 assert (B:(m*m-1)*((m-1)*(m*m-1)*Y*x)<=(m*m-1)*(m^3*(x'+E'))).
 { refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) (Z.le_trans _ _ _ A _)).
   - ring.
   - replace ((m*m-1)*(m^3*(x'+E'))) with (m^3*((m*m-1)*x'+(m*m-1)*E')) by ring. apply Z.mul_le_mono_nonneg_l;lia. }
 apply Z.mul_le_mono_pos_l in B;[exact B|exact N0].
Qed.
(* cleaner forms.  X' = 65536 X^4 is the next row's 4^P, so 262144 X^3 = 4 X'/X *)
Theorem four_most : 0<=E -> x'<=262144*X^3*(x+E).
Proof.
 intro E0. pose proof xe_nn as XE. pose proof four_up as H. pose proof m2 as M. assert (P3:0<m^3) by (apply Z.pow_pos_nonneg;lia).
 assert (Y:0<=262144*X^3*(x+E)) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|lia]).
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (m^3) P3)). refine (Z.le_trans _ _ _ H _).
 replace ((m-1)*(m*m-1)*(262144*X^3)*(x+E)) with ((m-1)*(m*m-1)*(262144*X^3*(x+E))) by ring.
 apply Z.mul_le_mono_nonneg_r;[exact Y|]. replace (m^3) with (m*(m*m)) by ring. nia.
Qed.
Theorem four_least : (m-2)*(262144*X^3)*x<=m*(x'+E').
Proof.
 pose proof four_low as H. pose proof m2 as M. pose proof (proj1 (mm_big l L)) as MB. change (2^41) with 2199023255552 in MB.
 destruct (Z.lt_ge_cases x 0) as [Neg|Xp].
 { pose proof next_nn as Nn. apply Z.le_trans with 0;[|apply Z.mul_nonneg_nonneg;lia].
   apply Z.mul_nonneg_nonpos;[apply Z.mul_nonneg_nonneg;[(clear - M;lia)|apply Z.mul_nonneg_nonneg;[(clear;lia)|apply Z.pow_nonneg;(clear - L M MB Neg X1;lia)]]|(clear - Neg;lia)]. }
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (m*m) ltac:(clear - M MB;nia))).
 replace (m*m*(m*(x'+E'))) with (m^3*(x'+E')) by ring. refine (Z.le_trans _ _ _ _ H).
 replace (m*m*((m-2)*(262144*X^3)*x)) with (4096*(X*X)*x*(64*X*(m*m*(m-2)))) by ring.
 replace ((m-1)*(m*m-1)*(262144*X^3-4096*X^2)*x) with (4096*(X*X)*x*((64*X-1)*((m-1)*(m*m-1)))) by ring.
 apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[|exact Xp];apply Z.mul_nonneg_nonneg;[(clear; lia)|apply Z.mul_nonneg_nonneg;(clear - M MB X1; lia)]|].
 (* (64X-1)(m^3-m^2-m+1) - 64X(m^3-2m^2) = 64X(m^2-m+1) - (m^3-m^2-m+1) >= 0 since X >= m *)
 assert (A:m*(m*m-m+1)<=64*X*(m*m-m+1)) by (apply Z.mul_le_mono_nonneg_r;(clear - M MB X1; nia)). clear - A M MB;lia.
Qed.
(* The edge at two.  AP' = 8 X' - 3 P' - 12 with X' = 65536 X^4; a is the 3 P' + 12 *)

End Link.
End lin3exv_law.
