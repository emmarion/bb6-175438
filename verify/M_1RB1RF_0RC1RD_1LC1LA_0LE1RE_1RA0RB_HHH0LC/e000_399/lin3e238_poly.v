From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e16_child lin3e27_geo lin3e38_k2 lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e227_upper lin3e237_value lin3e237_cycle lin3e237_affine lin3e39_sz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition weight3 := 5101691897353455419205012224016385.
Definition linear3 u k :=
 1394137577058638021331204391339426919496613885*u+
 20406767589488497980346791654850573*k.
Definition slope3 a :=
 365464800995110093780927098983457557850227834880000*a^3-
 41793060022660695585263629879170058240*a^2-
 9558566851143244999296128*a+1093078614004.
Lemma delta3 ka u :
 next3 ka u-u=weight3*vL lam2 (kap2K ka) u.
Proof.
 unfold next3,T4G,rcG,scG,reG,vL,muL,lam2,weight3.
 generalize (kap2K ka). intro k. ring.
Qed.
Lemma third_ff P : FF (pc3 P)=1024*(4^Z.of_nat P*4^Z.of_nat P).
Proof.
 unfold FF,pc3. replace (Z.of_nat (2*P+3+2)) with (5+(Z.of_nat P+Z.of_nat P)) by lia.
 rewrite !Z.pow_add_r by lia. reflexivity.
Qed.
Lemma slope_all k K UK a O E p c D o e b u v :
 let f:=phiG lam2 k K UK (128*a) O E p c D (1024*(a*a)) o e b in
 f v-f u=15*slope3 a*(v-u).
Proof.
 intros f. unfold f,phiG,gfG,EBG,Psi15G,g3G,rdG,rcG,rbG,scG,reG,muL,lam2,slope3. ring.
Qed.
Lemma cost_delta ka u v :
 cost3 ka v-cost3 ka u=15*slope3 (4^Z.of_nat (upperP ka))*(v-u).
Proof. unfold cost3. cbv zeta. rewrite third_ff. apply slope_all. Qed.
Lemma cost_sum ka u :
 give3 ka u+cost3 ka u=15*(linear3 u (kap2K ka)+CONL (upperP ka)).
Proof.
 unfold give3,cost3. cbv zeta. set (P:=upperP ka). unfold pc3.
 rewrite (EXphiG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (FF_LfG P) u).
 unfold SFG. unfold CONL,tollL,phi3,final3,odd3,pc3.
 f_equal. f_equal.
 generalize (kap2K ka). intro k. unfold linear3,rdG,rcG,rbG,scG,reG,muL,lam2. ring.
Qed.
