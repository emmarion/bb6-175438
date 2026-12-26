From BusyCoq Require TM.
From L3 Require lin3d40_hp.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e36_res lin3e212_merge lin3e36_resK lin3e115_entry lin3e89_pop lin3e92_crossz lin3e83_law lin3e115_e2 lin3s3_ret lin3e16_res lin3e78_old lin3e92_inv lin3e92_climb lin3e35_size lin3e20_asc lin3e9_unit lin3e9_inv lin3e220_front lin3e220_merge lin3e362_place.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pair12 ka a l :=
 resN l [lin3e78_old.chk ka (i8K ka a);lin3e78_old.chk ka (S (i8K ka a))].
Theorem tokens_early ka nn a l w r :
 (3<=ka)%nat -> fitsK ka nn -> (a+6<=nn)%nat ->
 capK ka<=tokJ ka (i6K ka a) 2 -> permit3 ka (i8K ka a) ->
 let P:=PK ka in let i:=i8K ka a in let t:=remT ka i 3 in
 let s:=exS P (Z.to_N t) in let n:=exN P (Z.to_N t) in
 0<=t /\ (s<=2*LpN (S P))%N /\ 3*Z.of_N s+Z.of_N n=KR P-3*t /\
 Z.of_N (bOf (S P) s)=KR P-4*t /\
 placed10 ka a (pair12 ka a l) w r -[tm]->+
 Arr l [Z.to_N (tokJ ka i 2);Z.to_N (tok1 ka i)] P s n (6*LpN P-4) (trainS P (N.of_nat w) r).
Proof.
 intros K F J C8 A P i t s n.
 destruct (prepare3 _ _ K A) as (V & C & W).
 destruct A as (H & C3 & _).
 set (b:=(a+2)%nat). set (u:=i6K ka a).
 assert (E:i6K ka b=i) by (unfold i6K,i,i8K,b;lia).
 change (i0K ka+(b+2)=i)%nat in E.
 fold i in V,C,W,H,C3. fold u in C8.
 destruct (first_gap ka nn b K F ltac:(unfold b;lia)
   ltac:(unfold i6K;rewrite E;exact V) ltac:(unfold i6K;rewrite E;exact C)) as (g & G & D).
 unfold i6K in D. rewrite E in D.
 change (tok1 ka u-2=Z.of_nat g+roomK ka (b+2)) in G.
 set (X:=Z.to_N (tok1 ka u)). set (Y:=Z.to_N (tokJ ka u 2)).
 pose proof (tok1_ge ka nn K F b ltac:(unfold b;lia)) as TX.
 change (6<=X)%N in TX. pose proof (capK_big ka K).
 assert (EX:Z.of_N X=tok1 ka u) by (unfold X in *;lia).
 assert (EY:Z.of_N Y=tokJ ka u 2) by (unfold Y;lia).
 set (k:=(6*Lp P)%nat). set (R:=trainS P (N.of_nat w) r).
 destruct (climb_tokJ_reg ka nn b l [] (repeat Tp (S k)) R X [Y] 1 g
    (remT ka i 2) K F ltac:(unfold b;lia) (Forall_nil _) eq_refl
    ltac:(repeat constructor;lia) EX ltac:(exact (f_equal (fun z=>[z]) EY))
    ltac:(lia) D ltac:(rewrite E;intros _;exact (conj V C)))
   as (_ & Bs & sf & nf & Ge & L & S1 & U & Run).
 rewrite E in L,U,Run. apply single_token in L as [L LT]. subst Bs.
 fold P in S1,U,Run.
 pose proof (tok_div3 ka K i 3 ltac:(lia) ltac:(unfold valOKh,expOK in *;lia)) as T.
 fold t in T. fold P in T.
 destruct (land_reg ka K i 3 ltac:(lia) W C3 t ltac:(fold P;lia)) as (T0 & Land).
 change (KR P+6-3*(Z.of_N Ge-Z.of_N (bOf (S P) sf))=tokJ ka i 3) in U.
 assert (N1:(Ge-bOf (S P) sf)%N=Z.to_N t) by lia.
 rewrite <-N1 in Land. pose proof (hl_K ka K) as HL. fold P in HL.
 assert (HP:(1<=P)%nat) by (unfold P,PK;lia).
 destruct (e9_unit P HP sf nf Ge (6*LpN P) (ls l (btoks [Z.to_N (tok1 ka i)]))
    R S1 ltac:(clear - N1 U T T0;lia) Land ltac:(clear - HL;lia)) as (S2 & _ & D2 & Q & Run2).
 rewrite N1 in S2,D2,Q,Run2. rewrite Z2N.id in D2,Q by lia.
 fold s n in S2,D2,Q,Run2. rewrite <- (KR_KU _ HP) in D2.
 split;[exact T0|]. split;[exact S2|]. split;[clear - D2;lia|]. split;[exact Q|].
 unfold placed10,pair12,tokens10. fold u X Y P i R.
 assert (Eq:N.to_nat (N.of_nat (6*Lp P+2))=S (S k)) by (clear - k;unfold k;lia). rewrite (walkS_chr _ _ _ _ k Eq).
 eapply progress_evstep_trans;[exact Run|].
 replace (N.to_nat (6*LpN P)) with k in Run2 by (unfold k;rewrite LpN_eq;lia).
 rewrite <- (lin3d40_hp.rs_rep k R) in Run2.
 unfold Arr. change (btoks [Z.to_N (tokJ ka i 2);Z.to_N (tok1 ka i)]) with
   ([2;N.to_nat (Z.to_N (tokJ ka i 2))]%nat++btoks [Z.to_N (tok1 ka i)]).
 rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka i 2))) with
    (6+3*N.to_nat sf+N.to_nat nf)%nat by (clear - LT;lia). exact Run2.
Qed.
Theorem merge_early ka nn a l w r :
 (3<=ka)%nat -> fitsK ka nn -> (a+6<=nn)%nat ->
 capK ka<=tokJ ka (i6K ka a) 2 -> permit3 ka (i8K ka a) -> (4100<=w)%nat ->
 let i:=i8K ka a in
 exists rho m, paidM ka i 3 rho m /\
 placed10 ka a (pair12 ka a l) w r -[tm]->+ mergedM ka l (kept ka i) w r rho m.
Proof.
 intros K F J C A W i.
 destruct (tokens_early ka nn a l w r K F J C A) as (T & S1 & U & Hb & R).
 destruct A as (V & _ & B).
 destruct (regular_merge ka i 3 l (kept ka i) w r _ _ K ltac:(lia) V B W T S1 U Hb)
   as (rho & m & H & D).
 exists rho,m. exact (conj H (progress_trans _ _ _ _ R D)).
Qed.
