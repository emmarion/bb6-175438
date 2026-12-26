From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e39_link lin3e41_tow lin3e523_paid lin3e524_update lin3e530_ledger lin3e570_row lin3e549_field lin3e635_phase.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma origin_equation l k K U A O E D F p b G :
 let c:=scG l k b in let x:=scG l k c in let v:=reG l k c in
 let g:=(A+1)*b+O-4+4*c-K-U in
 15*(G-4)=D-30*F*(A*v+E-(g-4))+
    15*((A+1)*v+O-3-(A*v+E)+(g-4))+5*(2*F+12*p+55) ->
 Sh0G l k K U A O E D F p x G.
Proof.
 intros c x v g H. unfold Sh0G.
 rewrite <-Z.mul_assoc,H.
 unfold x,g,v,c,EXG,Psi15G,g3G,tauG,T4G,rdG,rcG,rbG,scG,reG,lamNext,muL.
 ring.
Qed.
Lemma capital_equal l k a b :
 2<=l -> vL l k a=vL l k b -> a=b.
Proof.
 intros L E. unfold vL in E. apply (Z.mul_reg_l _ _ (l-1));lia.
Qed.
Lemma first_shape d r :
 let l:=dlam d in let k:=dkap d in let b:=rowPrice d r 2 in let c:=scG l k b in
 2<=l ->
 rowPrice d r 3=c /\ rowPrice d r 4=reG l k c /\ anchor d r 5=scG l k c.
Proof.
 intros l k b c L. unfold c,b,anchor,rowPrice,cycleCore,passAt,inputAt.
 fold l k. change (5-1)%nat with 4%nat. change (5/2-1)%nat with 1%nat.
 repeat split;apply (capital_equal l k);try exact L;
 rewrite ?vL_reG, !vL_scG, !exit_mass, !scaled_mass by (exact L || (cbn;lia));
 cbn [Nat.div Nat.divmod Nat.sub fst snd Z.of_nat Pos.of_succ_nat Pos.succ];
 ring.
Qed.
