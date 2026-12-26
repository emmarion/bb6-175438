From L3 Require lin3e22_climb lin3e35_wok lin3e503_price lin3e9_unit lin3r20_jumpc lin3s7_blk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR lin3e16_child.FF lin3r13_psi.psi.
From L3 Require Import lin3s7_blk lin3r20_jumpc lin3e22_climb lin3e35_wok lin3e503_price.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Definition upper_land P r :=
 let Y:=Y1 P r in let y:=Z.to_N Y in
 r mod 4=3 /\ 9*N.of_nat P+111<=r /\
 (0<=Y<2*4^Z.of_nat (S P))%Z /\ y mod 1024=768 /\
 solvent y 4 80 (P-4).
Lemma recover_word P Y w (hb:bool) : NF w -> length w=P ->
 (Z.of_N (Tv w)+(if hb then 4^Z.of_nat (S P) else 0)=Y)%Z ->
 (0<=Y<2*4^Z.of_nat (S P))%Z /\
 Z.to_N Y mod 4=0 /\ lowW (Z.to_N Y) P=w.
Proof.
 intros F L E. set (M:=4^N.of_nat (S P)).
 assert (U:Tv w+4<=M) by (unfold M;rewrite <-L;apply Tv_ub).
 assert (T:Z.of_N M=(4^Z.of_nat (S P))%Z) by (unfold M;rewrite N2Z.inj_pow,nat_N_Z;reflexivity).
 rewrite <-T in *. pose proof (lin3e22_climb.Tv_mod4 w) as D.
 assert (A:(0<=Y<2*Z.of_N M)%Z) by (destruct hb;lia).
 assert (R:Z.to_N Y mod M=Tv w).
 { symmetry. apply (N.mod_unique _ _ (if hb then 1 else 0));destruct hb;lia. }
 split;[exact A|]. split.
 - assert (V:M=4*4^N.of_nat P) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
   pose proof (N.div_mod (Z.to_N Y) M ltac:(lia)).
   pose proof (N.div_mod (Tv w) 4 ltac:(lia)).
   symmetry. apply (N.mod_unique _ _ (4^N.of_nat P*(Z.to_N Y/M)+Tv w/4));nia.
 - rewrite lin3r20_jumpc.lowW_mod. fold M. rewrite R,<-L. exact (lowW_Tv w F).
Qed.
Lemma make_word P Y :
 (0<=Y<2*4^Z.of_nat (S P))%Z -> Z.to_N Y mod 1024=768 ->
 exists hb:bool, (Z.of_N (Tv (lowW (Z.to_N Y) P))+
   (if hb then 4^Z.of_nat (S P) else 0)=Y)%Z.
Proof.
 intros B R. set (y:=Z.to_N Y) in *.
 assert (M:y mod 4=0).
 { pose proof (N.div_mod y 1024 ltac:(lia)). symmetry.
   apply (N.mod_unique _ _ (256*(y/1024)+192));lia. }
 pose proof (Tv_lowW y P) as T. rewrite M,N.add_0_r in T. rewrite T.
 set (a:=4^N.of_nat (S P)).
 assert (A:Z.of_N a=(4^Z.of_nat (S P))%Z) by (unfold a;rewrite N2Z.inj_pow,nat_N_Z;reflexivity).
 assert (E:Z.of_N y=Y) by (unfold y;rewrite Z2N.id by lia;reflexivity).
 destruct (N.lt_ge_cases y a) as [L|L].
 - exists false. rewrite N.mod_small by lia. lia.
 - exists true. replace (y mod a) with (y-a);[lia|apply (N.mod_unique _ _ 1);lia].
Qed.
