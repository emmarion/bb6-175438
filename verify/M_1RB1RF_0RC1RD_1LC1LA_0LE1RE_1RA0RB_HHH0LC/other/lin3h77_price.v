From L3 Require lin3e15_ucls lin3e20_zone lin3e221_loop lin3e267_class lin3e267_law lin3e270_range lin3e27_geo lin3e288_reserve lin3e302_positive lin3e302_pure lin3e302_slope lin3e304_many lin3e305_room lin3e311_kappa lin3e35_kap lin3e38_lvk lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e40_w4 lin3e40_x lin3e415_join lin3e41_tow lin3e42_fast lin3e514_deficit lin3e525_tick lin3e549_gate lin3e550_scale lin3e581_range lin3e9_inv lin3h32_line lin3h36_four lin3h41_class lin3h41_four lin3h41_mass lin3h41_ok lin3h42_mass lin3h42_nine lin3h42_rect lin3h51_adm lin3h54_rect lin3h75_stop.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_inv lin3e221_loop lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e42_fast lin3e525_tick.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four lin3h41_mass lin3h42_rect lin3h42_mass lin3h42_nine lin3h51_adm lin3h54_rect.
Local Open Scope nat_scope.
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation P4 := (Pnx up9).
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation rowRect := lin3h42_rect.rowRect.
From L3 Require Import lin3h75_stop.
Local Notation cfL := lin3h32_line.cfL.
Local Notation okG := lin3h32_line.okG.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation factor := lin3e302_pure.factor.
Local Notation lamNext := lin3e27_geo.lamNext.
Local Notation muL := lin3e27_geo.muL.
Local Notation childH := lin3e581_range.childH.
Local Notation ucb3 := lin3e39_ncfz.ucb3.
Local Notation residue := lin3e267_law.residue.
Local Notation RloG := lin3e15_ucls.RloG.
Local Notation vL := lin3e27_geo.vL.
Local Open Scope Z_scope.
Lemma next_four l : 4<=l -> 4<=lamNext l.
Proof. intro L. unfold lamNext,muL. assert (A:2<=l*(4*l-3)) by nia. nia. Qed.
Lemma cf_top l U K : 4<=l -> (K<=U)%nat -> cfL l U K<=4^Z.of_nat K*l^Z.of_nat U.
Proof.
 intros L H. unfold cfL. replace (Z.of_nat U) with (Z.of_nat K+Z.of_nat (U-K)) by lia.
 rewrite Z.pow_add_r by lia. rewrite Z.mul_assoc,<-Z.pow_mul_l.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|]. apply Z.pow_le_mono_l. unfold muL. lia.
Qed.
Lemma cf_fours l u k m : (k<=u)%nat -> lamNext l^Z.of_nat m*cfL l u k=cfL l (u+4*m) (k+2*m).
Proof.
 intro H. induction m as [|m IH].
 - replace (u+4*0)%nat with u by lia. replace (k+2*0)%nat with k by lia. change (Z.of_nat 0) with 0.
   rewrite Z.pow_0_r. ring.
 - replace (u+4*S m)%nat with (S (S (S (S (u+4*m))))) by lia. replace (k+2*S m)%nat with (S (S (k+2*m))) by lia.
   rewrite (lin3h41_mass.cf_four l (u+4*m) (k+2*m)) by lia. rewrite <-IH.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma cf_lams l u k d : (k<=u)%nat -> l^Z.of_nat d*cfL l u k=cfL l (u+d) k.
Proof.
 intro H. induction d as [|d IH].
 - replace (u+0)%nat with u by lia. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring.
 - replace (u+S d)%nat with (S (u+d)) by lia. rewrite (lin3h41_mass.cf_lam l (u+d) k) by lia. rewrite <-IH.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma cf_chain l u n U1 K1 U K : 4<=l -> (n<=u)%nat -> (K1<=U1)%nat -> (u+4*U1<=U)%nat -> (n+2*U1<=K)%nat -> (K<=U)%nat ->
 cfL (lamNext l) U1 K1*cfL l u n*l^Z.of_nat (U-(u+4*U1))<=4^Z.of_nat K1*cfL l U K.
Proof.
 intros L Hn HK1 HU HK HKU.
 pose proof (cf_top (lamNext l) U1 K1 (next_four l L) HK1) as A.
 pose proof (cf_fours l u n U1 Hn) as B.
 pose proof (cf_lams l (u+4*U1) (n+2*U1) (U-(u+4*U1)) ltac:(lia)) as C.
 replace (u+4*U1+(U-(u+4*U1)))%nat with U in C by lia.
 pose proof (lin3h42_nine.cf_rect l U (n+2*U1) U K L ltac:(lia) (le_n _) HK HKU) as D.
 pose proof (lin3h32_line.cf_pos l u n L) as Pb.
 assert (Pd:0<=l^Z.of_nat (U-(u+4*U1))) by (apply Z.pow_nonneg;lia).
 assert (Pf:0<=4^Z.of_nat K1) by (apply Z.pow_nonneg;lia).
 apply (Z.le_trans _ (4^Z.of_nat K1*lamNext l^Z.of_nat U1*cfL l u n*l^Z.of_nat (U-(u+4*U1)))).
 - apply Z.mul_le_mono_nonneg_r;[exact Pd|]. apply Z.mul_le_mono_nonneg_r;[lia|exact A].
 - replace (4^Z.of_nat K1*lamNext l^Z.of_nat U1*cfL l u n*l^Z.of_nat (U-(u+4*U1)))
     with (4^Z.of_nat K1*(l^Z.of_nat (U-(u+4*U1))*(lamNext l^Z.of_nat U1*cfL l u n))) by ring.
   rewrite B,C. apply Z.mul_le_mono_nonneg_l;[exact Pf|exact D].
Qed.
Lemma chain_alg (l s t q B B1 f a b c c1 W X e39:Z) :
 0<l -> 0<=s -> t=l*s -> 0<t -> 0<q -> 0<B -> 0<=B1 -> 0<f -> 0<=b -> 0<=W -> 0<=e39 -> 0<=c1<=a ->
 a*b*(q*t)<=f*c -> B*(c*W)<=2*l*X -> 2*e39*B1*f<=B*q ->
 e39*(s*(c1*(b*W)))*B1<=X.
Proof.
 intros L S0 Et T0 Q0 B0 B10 F0 b0 W0 E0 Hc H1 H2 H3.
 assert (QT:0<=q*t) by (apply Z.mul_nonneg_nonneg;lia).
 assert (S1:c1*b*(q*t)<=f*c).
 { apply (Z.le_trans _ (a*b*(q*t)));[|exact H1].
   apply Z.mul_le_mono_nonneg_r;[exact QT|]. apply Z.mul_le_mono_nonneg_r;lia. }
 assert (S1w:c1*b*(q*t)*W<=f*c*W) by (apply Z.mul_le_mono_nonneg_r;assumption).
 assert (S2:B*(c1*b*(q*t)*W)<=f*(2*l*X)).
 { apply (Z.le_trans _ (B*(f*c*W)));[apply Z.mul_le_mono_nonneg_l;lia|].
   replace (B*(f*c*W)) with (f*(B*(c*W))) by ring. apply Z.mul_le_mono_nonneg_l;[lia|exact H2]. }
 assert (ES:0<=e39*s*B1) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];lia).
 assert (S3:e39*s*B1*(B*(c1*b*(q*t)*W))<=e39*s*B1*(f*(2*l*X))) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (X0:0<=X).
 { assert (CW:0<=B*(c1*b*(q*t)*W)).
   { apply Z.mul_nonneg_nonneg;[lia|]. apply Z.mul_nonneg_nonneg;[|exact W0].
     apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact QT]. }
   assert (FX:0<=f*(2*l*X)) by lia.
   assert (LX:0<=2*l*X) by (apply (Z.mul_le_mono_pos_l _ _ f);lia).
   apply (Z.mul_le_mono_pos_l _ _ (2*l));lia. }
 assert (S4:e39*s*B1*(f*(2*l*X))<=B*q*t*X).
 { replace (e39*s*B1*(f*(2*l*X))) with ((2*e39*B1*f)*(l*s*X)) by ring. rewrite <-Et.
   replace (B*q*t*X) with ((B*q)*(t*X)) by ring. apply Z.mul_le_mono_nonneg_r;[|exact H3].
   apply Z.mul_nonneg_nonneg;lia. }
 assert (BQT:0<B*q*t) by (apply Z.mul_pos_pos;[apply Z.mul_pos_pos|];assumption).
 apply (Z.mul_le_mono_pos_l _ _ (B*q*t) BQT).
 replace (B*q*t*(e39*(s*(c1*(b*W)))*B1)) with (e39*s*B1*(B*(c1*b*(q*t)*W))) by ring.
 lia.
Qed.
Lemma corner_T l X W B B1 c1 (u n U1 K1 U K:nat) :
 4<=l -> 0<=W -> 1<=B1 -> (n<=u)%nat -> (K1<=U1)%nat -> (u+4*U1+8<=U)%nat -> (n+2*U1<=K)%nat -> (K<=U)%nat ->
 B*(cfL l U K*W)<=2*l*X ->
 2^40*B1*4^Z.of_nat K1<=B*l^Z.of_nat (U-(u+4*U1+8)) ->
 0<=c1<=cfL (lamNext l) U1 K1 ->
 2^39*(l^7*(c1*(cfL l u n*W)))*B1<=X.
Proof.
 intros L W0 B1p Hn HK1 HU HK HKU Cb Sl Hc.
 pose proof (cf_chain l u n U1 K1 U K L Hn HK1 ltac:(lia) HK HKU) as Ch.
 replace (U-(u+4*U1))%nat with ((U-(u+4*U1+8))+8)%nat in Ch by lia.
 rewrite Nat2Z.inj_add,Z.pow_add_r in Ch by lia. change (Z.of_nat 8) with 8 in Ch.
 pose proof (lin3h32_line.cf_pos l u n L) as Pb.
 assert (Q0:0<l^Z.of_nat (U-(u+4*U1+8))) by (apply Z.pow_pos_nonneg;lia).
 assert (F0:0<4^Z.of_nat K1) by (apply Z.pow_pos_nonneg;lia).
 assert (S0:0<l^7) by (apply Z.pow_pos_nonneg;lia).
 assert (E8:l^8=l*l^7) by (change 8 with (Z.succ 7);rewrite Z.pow_succ_r by lia;reflexivity).
 change (2^40) with (2*2^39) in Sl. assert (E39:0<2^39) by reflexivity.
 revert Ch Cb Sl Hc Pb Q0 F0 S0 E8 E39.
 generalize (cfL (lamNext l) U1 K1) (cfL l u n) (cfL l U K) (l^Z.of_nat (U-(u+4*U1+8))) (4^Z.of_nat K1) (l^7) (l^8) (2^39).
 intros a b c q f s t e39 Ch Cb Sl Hc Pb Q0 F0 S0 E8 E39.
 assert (B0:0<B).
 { assert (A1:0<2*e39*B1*f) by (apply Z.mul_pos_pos;[apply Z.mul_pos_pos|];lia).
   destruct (Z_lt_le_dec 0 B) as [Y|Y];[exact Y|exfalso].
   assert (A2:B*q<=0) by (apply Z.mul_nonpos_nonneg;lia). lia. }
 apply (chain_alg l s t q B B1 f a b c c1 W X e39);try lia;assumption.
Qed.
Lemma factor_small P l V B : 2<=l -> 0<=V -> 1<=B -> 2^39*(l^7*V)*B<=4^Z.of_nat P ->
 1024*B*(factor P l*V)<=(lamNext l-1)*(4^Z.of_nat P)^4.
Proof.
 intros L V0 B1 T. pose proof (lin3e302_positive.factor_pos P l L) as FP.
 unfold lin3e302_pure.factor,lin3e302_pure.multiplier in *.
 assert (F5:4^Z.of_nat (2*P+5)=1024*(4^Z.of_nat P)^2).
 { replace (Z.of_nat (2*P+5)) with (5+Z.of_nat P*2) by lia. rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity. }
 assert (PA:1<=4^Z.of_nat P) by (apply (Z.pow_le_mono_r 4 0);lia).
 set (p:=4^Z.of_nat P) in *.
 set (A:=128*p) in *. set (F:=4^Z.of_nat (2*P+5)) in *.
 assert (PF:1<=F) by (rewrite F5;nia).
 pose proof (lin3h41_ok.slope_top l A F L ltac:(unfold A;lia) PF) as S.
 pose proof (lin3h41_ok.seven_top l L) as S7.
 pose proof (lin3e27_geo.lamNext_ge l L) as LG.
 assert (SP:0<=lin3e302_slope.spread l) by (unfold lin3e302_slope.spread,muL;nia).
 set (LL:=lamNext l) in *. set (sp:=lin3e302_slope.spread l) in *. set (sl:=lin3e302_slope.slope l A F) in *.
 set (bb:=l*muL l^3) in *.
 assert (E1:(LL-1)*0<=sp*sl*V) by (rewrite Z.mul_0_r;apply Z.mul_nonneg_nonneg;lia).
 assert (E2:sp*sl*V<=(LL-1)*(sp*(2*F*A*bb)*V)).
 { replace ((LL-1)*(sp*(2*F*A*bb)*V)) with (sp*((LL-1)*(2*F*A*bb))*V) by ring.
   apply Z.mul_le_mono_nonneg_r;[exact V0|]. apply Z.mul_le_mono_nonneg_l;[exact SP|exact S]. }
 assert (E3:sp*(2*F*A*bb)*V<=2560*l^7*(A*F)*V).
 { apply Z.mul_le_mono_nonneg_r;[exact V0|].
   replace (sp*(2*F*A*bb)) with (2*sp*bb*(A*F)) by ring.
   apply Z.mul_le_mono_nonneg_r;[unfold A;nia|exact S7]. }
 assert (E4:2560*l^7*(A*F)*V=335544320*(p^3*(l^7*V))) by (unfold A;rewrite F5;ring).
 assert (Y0:0<=l^7*V) by (apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|exact V0]).
 apply (lin3h41_ok.size_alg LL 0 (sp*sl*V) p (l^7*V) B LG ltac:(lia) Y0 B1 E1);[|exact T].
 eapply Z.le_trans;[exact E2|]. apply Z.mul_le_mono_nonneg_l;[lia|]. rewrite <-E4. exact E3.
Qed.
Lemma corner_up l' p B1 M : 2<=l' -> 0<=p -> 1<=B1 -> 0<=M -> 1024*B1*M<=(l'-1)*p^4 -> B1*M<=2*l'*(65536*p^4).
Proof.
 intros L P0 B1p M0 H. assert (P4:0<=p^4) by (apply Z.pow_nonneg;exact P0).
 assert (A:B1*M<=1024*B1*M) by nia. assert (C:(l'-1)*p^4<=2*l'*(65536*p^4)) by nia. lia.
Qed.
Lemma pnx_pow P : 4^Z.of_nat (Pnx P)=65536*(4^Z.of_nat P)^4.
Proof.
 unfold Pnx. replace (Z.of_nat (4*P+8)) with (8+Z.of_nat P*4) by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma three_corner ka W U K : (6<=ka)%nat -> (K<=U)%nat ->
 priceTest (lamT 2) (threshold ka 2) (lamT 2^Z.of_nat U*W) K ->
 1*(cfL (lamT 2) U K*W)<=2*lamT 2*4^Z.of_nat (lin3e38_lvl.PL ka 3).
Proof.
 intros Hk HK Pt. unfold lin3e549_gate.priceTest in Pt. assert (K3:(3<=ka)%nat) by lia.
 pose proof (lin3e311_kappa.threshold_bound ka 2 (lin3e311_kappa.next_constant ka 1 K3
   (lin3e311_kappa.next_constant ka 0 K3 (lin3e550_scale.root_constant ka Hk)))) as Tb.
 unfold lin3e305_room.row_scale in Tb.
 pose proof (lin3h75_stop.cf_split (lamT 2) U K HK) as S.
 pose proof (lin3h41_four.lam_low 2) as L.
 assert (Lp:0<lamT 2^Z.of_nat K) by (apply Z.pow_pos_nonneg;lia).
 revert Pt Tb S Lp.
 generalize (lamT 2) (threshold ka 2) (cfL (lamT 2) U K) (lamT 2^Z.of_nat K) (muL (lamT 2)^Z.of_nat K) (lamT 2^Z.of_nat U)
   (4^Z.of_nat (lin3e38_lvl.PL ka 3)).
 intros l th c lk mk lu X Pt Tb S Lp.
 assert (A:lk*(c*W)<lk*th).
 { replace (lk*(c*W)) with ((c*lk)*W) by ring. rewrite S. replace (mk*lu*W) with (mk*(lu*W)) by ring. exact Pt. }
 apply Z.mul_lt_mono_pos_l in A;[|exact Lp]. lia.
Qed.
Theorem tower_valueP ka i cl h kc jc kk a b w V V0 v v0 B1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 (6<=ka)%nat -> (2<=i<=99)%nat -> 1<=B1 ->
 (mZ (span ka (S i)) | 15*(factor P l*V)) ->
 0<=V0<=V -> 2^39*(l^7*V)*B1<=4^Z.of_nat P ->
 vL (dlam e1) (dkap e1) v=factor P l*V -> vL (dlam e1) (dkap e1) v0=factor P l*V0 -> 4^Z.of_nat P<=v0 ->
 okG e1 v /\ 1024*B1*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4.
Proof.
 intros e e1 P l K I B1p DW V0p T M M0 Lo0.
 assert (K3:(3<=ka)%nat) by lia.
 destruct (lin3h41_class.upper_widths ka (S i) K ltac:(lia)) as (W1 & W2). unfold childH in W1,W2.
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:(lia))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 pose proof (regA_PL ka (S (S i)) K3) as R. change (lin3e38_lvl.PL ka (S (S i))) with P in R.
 assert (L2:2<=l) by (change (2<=lamT (S i));pose proof (lin3h41_four.lam_low (S i));lia).
 apply (lin3h41_ok.next_ok e e1 V V0 v v0 B1 (tower_ok ka (S i) a b w K ltac:(lia)) eq_refl eq_refl EP EL EK eq_refl).
 - destruct R as ((Bd & _) & _). change (Z.of_N (RloG ucb3 (Pnx P))<=4^Z.of_nat P).
   pose proof (lin3e38_lvk.p4_lin P ltac:(lia)) as PL4. unfold lin3e15_ucls.RloG,Pnx. change (lin3e15_ucls.ub ucb3) with 3%N.
   clearbody P. clear - Bd PL4. lia.
 - exact R.
 - exact L2.
 - change (0<=kapT ka (S (S i))). exact (lin3e305_room.kap_all ka (S (S i)) K3).
 - exact B1p.
 - exact M.
 - exact M0.
 - exact V0p.
 - exact Lo0.
 - exact T.
 - change (v mod mZ (span ka (S i))=residue ka (span ka (S i)) (S i)).
   apply (lin3h41_class.upper_class ka (S i) ucb3 (span ka (S i)) a b w (span ka (S i)) (factor P l*V) 1 v K3 ltac:(lia) DW).
   unfold lin3h32_line.massG. rewrite Z.mul_1_l. exact M.
Qed.
Theorem next_price0 ka i cl h kc jc kk a b w W x U K u rs G U1 K1 B B1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 let W1:=factor P l*(cfL l u (length rs-1)*W) in
 (6<=ka)%nat -> (2<=i<=99)%nat -> rowRect e W x U K -> (K<=U)%nat ->
 B*(cfL l U K*W)<=2*l*4^Z.of_nat P ->
 1<=B1 -> (K1<=U1)%nat -> 2^40*B1*4^Z.of_nat K1<=B*l^Z.of_nat (U-(u+4*U1+8)) ->
 (mZ (span ka (S i)) | 15*W) -> (mZ (childH ka (S i)) | 15*W) ->
 ladderG e W u 0 rs -> (1<=length rs<=S u)%nat -> (u+4*U1+8<=U)%nat -> (length rs+2*U1+4<=K)%nat -> rich P G ->
 readyGap e (rs,G,None,None) ->
 rowRect e1 W1 (xinR e x u rs G) U1 K1 /\
 B1*(cfL (dlam e1) U1 K1*W1)<=2*dlam e1*4^Z.of_nat (dP e1).
Proof.
 intros e e1 P l W1 Hka I RG HKU Cb B1p HK1 Sl DW DWc L Hn HU HK Ri G0.
 assert (K3:(3<=ka)%nat) by lia.
 pose proof RG as (HD & HA & H4 & Hl & HW & Hin & Htest & _).
 destruct (lin3h41_class.upper_widths ka (S i) Hka ltac:(lia)) as (Wa & Wb). unfold childH in Wa,Wb.
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:(lia))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 set (x1:=xinR e x u rs G) in *.
 assert (Hin1:forall m, (m<=U1)%nat -> lin3h32_line.massG e1 W1 (dlam e1^Z.of_nat m) (x1 m)).
 { intros m Hm. exact (lin3h42_mass.input_lawQ e W x U K RG e1 u rs G m EL EK L Hn ltac:((clear - DW DWc ER HU Hl Hm P e e1 l; lia)) ltac:((clear - DW DWc HK Hl Hm P e e1 l; lia)) Ri G0). }
 assert (Lo0:4^Z.of_nat P<=x1 0%nat).
 { assert (Y2:0<=dkap e) by exact (lin3e305_room.kap_all ka (S i) K3).
   assert (Lo1:1<=dlo e) by (change (1<=Z.of_N (RloG cl (lin3e38_lvl.PL ka (S (S i)))));unfold lin3e15_ucls.RloG;lia).
   exact (lin3h42_nine.born_floor e W x U K u rs G RG Y2 Lo1 L Hn ltac:(lia) ltac:(lia) Ri G0). }
 assert (Hl4:4<=l) by exact Hl.
 pose proof (lin3h32_line.cf_pos l u (length rs-1) Hl4) as Cb0.
 set (V0:=cfL l u (length rs-1)*W) in *.
 assert (V00:0<=V0) by (apply Z.mul_nonneg_nonneg;[lia|exact HW]).
 assert (M0:vL (dlam e1) (dkap e1) (x1 0%nat)=factor P l*V0).
 { pose proof (Hin1 0%nat ltac:(lia)) as M0. unfold lin3h32_line.massG in M0.
   change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. exact M0. }
 assert (L1:4<=dlam e1) by (change (4<=lamT (S (S i)));pose proof (lin3h41_four.lam_low (S (S i)));lia).
 assert (L2:2<=l) by lia.
 assert (W10:0<=W1).
 { unfold W1. apply Z.mul_nonneg_nonneg;[|exact V00].
   pose proof (lin3e302_positive.factor_pos P l ltac:(lia)). lia. }
 assert (TT:forall c1, 0<=c1<=cfL (dlam e1) U1 K1 -> 2^39*(l^7*(c1*V0))*B1<=4^Z.of_nat P).
 { intros c1 Hc. rewrite EL in Hc. unfold V0.
   exact (corner_T l (4^Z.of_nat P) W B B1 c1 u (length rs-1) U1 K1 U K Hl4 HW B1p ltac:((clear - DW DWc ER Hl4 Hn e1 l; lia)) HK1 HU ltac:((clear - DW DWc HK Hl4 Hn e1 l; lia)) HKU Cb Sl Hc). }
 assert (OKr:forall u1 k1 v, (k1<=u1)%nat -> (u1<=U1)%nat -> (k1<=K1)%nat -> lin3h32_line.massG e1 W1 (cfL (dlam e1) u1 k1) v -> okG e1 v).
 { intros u1 k1 v Hk Hu Hkk M.
   pose proof (lin3h32_line.cf_pos (dlam e1) u1 k1 L1) as C5.
   pose proof (lin3h42_nine.cf_rect (dlam e1) u1 k1 U1 K1 L1 Hk Hu Hkk HK1) as C5t.
   set (c5:=cfL (dlam e1) u1 k1) in *.
   apply (proj1 (tower_valueP ka i cl h kc jc kk a b w (c5*V0) V0 v (x1 0%nat) B1 Hka I B1p
     ltac:(unfold V0;
       replace (factor (dP (descriptor ka i cl h kc jc kk)) (dlam (descriptor ka i cl h kc jc kk))*(c5*(cfL l u (length rs-1)*W)))
         with (factor P l*c5*(cfL l u (length rs-1)*W)) by (unfold P,l,e;ring);
       replace (15*(factor P l*c5*(cfL l u (length rs-1)*W))) with (15*((factor P l*c5)*(cfL l u (length rs-1)*W))) by ring;
       exact (lin3h54_rect.div_up _ _ _ _ DW))
     ltac:(split;[exact V00|clear - C5 V00;nia])
     (TT c5 ltac:(lia))
     ltac:(unfold lin3h32_line.massG in M;change (vL (dlam e1) (dkap e1) v=factor P l*(c5*V0));rewrite M;unfold W1;ring)
     M0 Lo0)). }
 split.
 - assert (DW1:(mZ (childH ka (S i)) | 15*W1)) by (unfold W1;exact (lin3h54_rect.div_up _ _ _ _ DWc)).
   apply (lin3h42_rect.rect_of e1 W1 x1 0%nat U1 K1);[|exact Hin1|exact OKr].
   apply (lin3h41_class.aligned_row ka (S i) ucb3 (span ka (S i)) a b w W1 x1 0%nat Hka ltac:(lia)).
   + exact DW1.
   + exact (tower_ok ka (S i) a b w Hka ltac:(lia)).
   + exact (regA_PL ka (S (S (S i))) K3).
   + change (4<=dP e1)%nat. rewrite EP. unfold Pnx. lia.
   + exact L1.
   + exact W10.
   + intros u0 Hu0. apply Hin1. lia.
   + intros u1 k1 v Hk Hu M. exact (OKr u1 k1 v Hk ltac:(lia) ltac:(lia) M).
 - pose proof (lin3h32_line.cf_pos (dlam e1) U1 K1 L1) as C5.
   set (c5:=cfL (dlam e1) U1 K1) in *.
   assert (CV:0<=c5*V0) by (apply Z.mul_nonneg_nonneg;lia).
   pose proof (factor_small P l (c5*V0) B1 L2 CV B1p (TT c5 ltac:(lia))) as Fs.
   rewrite EP,pnx_pow,EL. fold P.
   assert (FP:0<factor P l) by (apply lin3e302_positive.factor_pos;exact L2).
   apply (corner_up (lamNext l) (4^Z.of_nat P) B1 (c5*W1) (lin3e27_geo.lamNext_ge l L2) ltac:(apply Z.pow_nonneg;lia) B1p).
   + apply Z.mul_nonneg_nonneg;lia.
   + unfold W1. replace (c5*(factor P l*V0)) with (factor P l*(c5*V0)) by ring. exact Fs.
Qed.
Theorem four_price ka w a b w' c0 x U3 K3 u rs G U5 K5 B B1 :
 let e:=e4 ka w in let e5:=lin3e267_class.d5K ka a b w' in let P:=dP e in let W:=W4 ka c0 in
 let W5:=factor P (lamT 2)*(cfL (lamT 2) u (length rs-1)*W) in
 (9<=ka<=17)%nat -> rowRect e W x U3 K3 -> (K3<=U3)%nat -> 0<=c0 -> (lam2^2 | c0) ->
 B*(cfL (lamT 2) U3 K3*W)<=2*lamT 2*4^Z.of_nat P ->
 1<=B1 -> (K5<=U5)%nat -> 2^40*B1*4^Z.of_nat K5<=B*lamT 2^Z.of_nat (U3-(u+4*U5+8)) ->
 ladderG e W u 0 rs -> (1<=length rs<=S u)%nat -> (u+4*U5+8<=U3)%nat -> (length rs+2*U5+4<=K3)%nat ->
 rich P G -> readyGap e (rs,G,None,None) ->
 rowRect e5 W5 (xinR e x u rs G) U5 K5 /\
 B1*(cfL (lamT 3) U5 K5*W5)<=2*lamT 3*4^Z.of_nat (dP e5).
Proof.
 intros e e5 P W W5 K RG HKU C0 D0 Cb B1p HK5 Sl L Hn HU3 HK3 Ri G0.
 assert (K3':(3<=ka)%nat) by lia. assert (K6:(6<=ka)%nat) by lia.
 pose proof RG as (_ & _ & _ & _ & HW & _).
 pose proof (lin3e267_class.ch45_K ka (ka+9) (S (ka+9)) w a b w' K3') as (EP & EL & EK & ER). fold e e5 in EP,EL,EK,ER.
 assert (El4:dlam e=lamT 2) by reflexivity.
 assert (El5:dlam e5=lamT 3) by reflexivity.
 pose proof (lin3h41_four.lam_low 2) as L2. pose proof (lin3h41_four.lam_low 3) as L3.
 pose proof (lin3e305_room.kap_all ka 3 K3') as Y3.
 pose proof (regA_PL ka 3 K3') as R. change (lin3e38_lvl.PL ka 3) with P in R.
 set (x5:=xinR e x u rs G) in *.
 assert (Hin5:forall m, (m<=U5)%nat -> lin3h32_line.massG e5 W5 (dlam e5^Z.of_nat m) (x5 m)).
 { intros m Hm. exact (lin3h42_mass.input_lawQ e W x U3 K3 RG e5 u rs G m EL EK L Hn ltac:((clear - D0 ER HU3 Hm L2 e5; lia)) ltac:((clear - D0 ER HK3 Hm L2 e5; lia)) Ri G0). }
 assert (Lo0:4^Z.of_nat P<=x5 0%nat).
 { exact (lin3h42_nine.born_floor e W x U3 K3 u rs G RG (lin3e305_room.kap_all ka 2 K3')
      ltac:(change (dlo e) with (lin3e40_w4.lo4K ka);unfold lin3e40_w4.lo4K,lin3e15_ucls.RloG;(clear - D0 L2 e5; lia))
      L Hn ltac:((clear - D0 ER HK5 HU3 L2 e5; lia)) ltac:((clear - D0 HK3 L2 e5; lia)) Ri G0). }
 pose proof (lin3h32_line.cf_pos (lamT 2) u (length rs-1) L2) as CF.
 set (cf:=cfL (lamT 2) u (length rs-1)) in *.
 pose proof (lin3e302_positive.factor_pos P (lamT 2) ltac:(lia)) as FP.
 assert (V00:0<=cf*W) by (apply Z.mul_nonneg_nonneg;lia).
 assert (W50:0<=W5) by (unfold W5;apply Z.mul_nonneg_nonneg;lia).
 set (v0:=x5 0%nat) in *.
 assert (M0:vL (dlam e5) (dkap e5) v0=factor P (lamT 2)*(cf*W)).
 { pose proof (Hin5 0%nat ltac:(lia)) as M0. fold v0 in M0. unfold lin3h32_line.massG in M0.
   change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. exact M0. }
 destruct (lin3h41_class.upper_widths ka 2 K6 ltac:(lia)) as (W1 & W2).
 assert (Wd:(2*S (ka+11)<=PbK ka)%nat) by (unfold lin3e581_range.childH,lin3e270_range.span in W1;lia).
 assert (TT:forall c1, 0<=c1<=cfL (lamT 3) U5 K5 -> 2^39*(lamT 2^7*(c1*(cf*W)))*B1<=4^Z.of_nat P).
 { intros c1 Hc. unfold cf.
   exact (corner_T (lamT 2) (4^Z.of_nat P) W B B1 c1 u (length rs-1) U5 K5 U3 K3 L2 HW B1p ltac:((clear - D0 ER Hn L2 e5; lia)) HK5 HU3 ltac:((clear - D0 HK3 Hn L2 e5; lia)) HKU Cb Sl Hc). }
 assert (OK:forall u1 k1 v, (k1<=u1)%nat -> (u1<=U5)%nat -> (k1<=K5)%nat -> lin3h32_line.massG e5 W5 (cfL (dlam e5) u1 k1) v ->
   okG e5 v).
 { intros u1 k1 v Hk Hu Hkk M.
   pose proof (lin3h32_line.cf_pos (dlam e5) u1 k1 ltac:(rewrite El5;exact L3)) as C5.
   assert (C5t:cfL (dlam e5) u1 k1<=cfL (lamT 3) U5 K5).
   { rewrite El5. exact (lin3h42_nine.cf_rect (lamT 3) u1 k1 U5 K5 L3 Hk Hu Hkk HK5). }
   set (c5:=cfL (dlam e5) u1 k1) in *.
   apply (proj1 (lin3h41_ok.next_ok e e5 (c5*(cf*W)) (cf*W) v v0 B1 (lin3e267_class.fifth_ok ka a b w' K3') eq_refl eq_refl EP EL EK eq_refl
     (lin3e415_join.fifth_low P (proj1 R)) R ltac:(rewrite El4;(clear - D0 L2; lia)) Y3 B1p
     ltac:(unfold lin3h32_line.massG in M;rewrite M;unfold W5;apply lin3h41_four.alg6)
     M0 ltac:(split;[exact V00|(clear - C5 CF D0 ER FP HW L2 P W c5 cf e5; nia)]) Lo0 ltac:(rewrite El4;exact (TT c5 ltac:((clear - C5 C5t D0 c5; lia))))
     (lin3h41_class.upper_class ka 2 lin3e40_x.ucf3A (ka+11) a b w' (ka+11) W5 c5 v K3' Wd
       (lin3h41_four.unit_div ka (ka+11) _ cf c0 K6 ltac:((clear - D0 K; lia)) D0) M))). }
 split.
 - apply (lin3h42_rect.rect_of e5 W5 x5 0%nat U5 K5);[|exact Hin5|exact OK].
   apply (lin3h41_class.aligned_row ka 2 lin3e40_x.ucf3A (ka+11) a b w' W5 x5 0%nat K6 ltac:(lia)).
   + apply (lin3h41_four.unit_div ka _ _ cf c0 K6);[unfold lin3e581_range.childH,lin3e270_range.span;lia|exact D0].
   + exact (lin3e267_class.fifth_ok ka a b w' K3').
   + exact (regA_PL ka 4 K3').
   + change (4<=dP e5)%nat. rewrite EP. unfold Pnx. lia.
   + change (4<=dlam e5). rewrite El5. exact L3.
   + exact W50.
   + intros u0 Hu0. apply Hin5. lia.
   + intros u1 k1 v Hk Hu M. exact (OK u1 k1 v Hk ltac:((clear - D0 ER Hu L2 e5; lia)) ltac:((clear - D0 ER Hk Hu L2 e5; lia)) M).
 - pose proof (lin3h32_line.cf_pos (lamT 3) U5 K5 L3) as C5.
   set (c5:=cfL (lamT 3) U5 K5) in *.
   assert (CV:0<=c5*(cf*W)) by (apply Z.mul_nonneg_nonneg;lia).
   pose proof (factor_small P (lamT 2) (c5*(cf*W)) B1 ltac:(lia) CV B1p (TT c5 ltac:(lia))) as Fs.
   rewrite EP,pnx_pow. fold P. change (lamT 3) with (lamNext (lamT 2)).
   apply (corner_up (lamNext (lamT 2)) (4^Z.of_nat P) B1 (c5*W5) (lin3e27_geo.lamNext_ge (lamT 2) ltac:(lia)) ltac:(apply Z.pow_nonneg;lia) B1p).
   + apply Z.mul_nonneg_nonneg;lia.
   + unfold W5. replace (c5*(factor P (lamT 2)*(cf*W))) with (factor P (lamT 2)*(c5*(cf*W))) by ring. exact Fs.
Qed.
