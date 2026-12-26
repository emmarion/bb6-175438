From L3 Require lin3e110_c0 lin3e27_geo lin3e302_pure lin3e302_slope lin3e591_transfer lin3e783_coeff lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e110_c0 lin3e302_slope lin3e302_pure lin3e591_transfer.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e39_inst.lamT.
From L3 Require Import lin3e783_coeff.
Local Open Scope Z_scope.
Lemma scale_back P l V X : 2<=l ->
 lamNext l*X=factor P l*(muL l*(l^3*V)) ->
 muL l*X=factor P l*l*V.
Proof.
 intros H E. assert (M:0<muL l) by (unfold muL;lia).
 apply (Z.mul_reg_l _ _ (l^2*muL l));[nia|].
 replace (l^2*muL l*(muL l*X)) with (lamNext l*X) by (unfold lamNext;ring).
 rewrite E. ring.
Qed.
Theorem prior_offset P l V X A h :
 2<=l -> (h<P)%nat -> offsetAt h l V A ->
 lamNext l*X=factor P l*(muL l*(l^3*V)) ->
 offsetAt h (lamNext l) X (earlyGain l*A).
Proof.
 intros L H [q E] W.
 destruct (slope_origin l h P H) as [b B].
 pose proof (scale_back _ _ _ _ L W) as D.
 unfold factor,lin3e302_pure.multiplier in D. rewrite B in D.
 assert (U:lamNext l-1=spread l*(l-1)) by (unfold spread,lamNext,muL;ring).
 assert (G:slope l 0 0*l=muL l*earlyGain l) by (unfold slope,lamNext,earlyGain;ring).
 set (Y:=15*X+(lamNext l-1)*(earlyGain l*A)).
 assert (T:muL l*Y=spread l*l*(slope l 0 0*q+b*(15*V))*mZ h).
 { unfold Y. rewrite Z.mul_add_distr_l,(Z.mul_comm (muL l) (15*X)),<-Z.mul_assoc,
      (Z.mul_comm X (muL l)),D,U.
   replace (15*(spread l*(slope l 0 0+b*mZ h)*l*V)) with
      (spread l*l*(slope l 0 0*(15*V)+b*mZ h*(15*V))) by ring.
   replace (muL l*(spread l*(l-1)*(earlyGain l*A))) with
     (spread l*(l-1)*(muL l*earlyGain l)*A) by ring.
   rewrite <-G,E.
   ring. }
 assert (I:Y mod mZ h=0).
 { apply (odd_cancel (muL l));[apply Z.odd_spec;exists (2*l-2);unfold muL;lia|].
   rewrite T. apply Z.mod_mul. pose proof (mZ_pos h);lia. }
 apply Z.mod_divide in I;[|pose proof (mZ_pos h);lia].
 destruct I as [t T0]. exists t. rewrite <-T0. unfold Y. ring.
Qed.
