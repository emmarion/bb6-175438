From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_link.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition slope l A F :=
 let m:=muL l in let L:=lamNext l in
 let c:=(A+1+4*l)*m^2 in let b:=l*m^3 in
 (L-1)*2*F*(A*b-c)+b+c+L*(4*m-A*m^2).
Lemma difference l k K U A O E Z0 C D F p J V B :
 let X:=EXG l k K U A O E D F p in let Y:=phiG l k K U A O E Z0 C D F J V B in
 X 1-X 0+lamNext l*(Y 1-Y 0)=15*slope l A F.
Proof.
 intros X Y. unfold X,Y,slope,EXG,phiG,gfG,EBG,Psi15G,g3G,rdG,rcG,rbG,scG,reG.
 ring.
Qed.
Definition spread l := (4*l+1)*(l*muL l+1).
Lemma shift_const l k x :
 (lamNext l-1)*x+tauG l k=spread l*vL l k x.
Proof. unfold spread,lamNext,vL,tauG,T4G,rcG,scG,reG,muL. ring. Qed.
Lemma cancel L t G r x e a b c k w :
 L*15*(G-4)=a*(x-t)+L*e ->
 15*r=15*G+(b+c*x) ->
 15*k=(1-L)*(60+e+b)+(a+c)*t ->
 a+L*c=15*w ->
 L*vL L k r=w*((L-1)*x+t).
Proof.
 intros S0 R K W. unfold vL.
 apply (Z.mul_reg_l _ _ 15);[lia|].
 replace (15*(L*((L-1)*r+k))) with (L*((L-1)*(15*r)+15*k)) by ring.
 rewrite R,K.
 replace (15*(w*((L-1)*x+t))) with (15*w*((L-1)*x+t)) by ring.
 rewrite <-W.
 replace (L*((L-1)*(15*G+(b+c*x))+((1-L)*(60+e+b)+(a+c)*t)))
   with ((L-1)*(L*15*(G-4))+L*((L-1)*(60+b+c*x)+((1-L)*(60+e+b)+(a+c)*t))) by ring.
 rewrite S0. ring.
Qed.
