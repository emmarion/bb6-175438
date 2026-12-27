(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure e106_to_e194_cut e126_to_e402_gate e131_to_f44_vnil e197_to_e213_contact e213_to_e220_choice
 e234_to_h08_back e30_to_e40_chk e52_to_e53_q3 e93_to_e612_life m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e249_end.
Import lin3e82_word lin3e107_cfold lin3e240_count lin3e240_train lin3e214_end lin3e240_finish lin3e249_train lin3e249_guard lin3e126_foldz
 lin3e133_foldv lin3e133_vlife lin3e249_range lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition endV5 z J := -8*J-16+32*p4 z.
Definition out5 z J g : sst := (KE,[],(2+z)%nat,endV5 z J-Z.of_nat g).
Lemma end5_guard z J g : (10<=z)%nat ->
 bres J=2%nat -> p4 z<=32*J -> 2*J<=7*p4 z -> p4 z<=Z.of_nat g ->
 vendV (phase4 z J) (N.of_nat g)=Some (out5 z J g).
Proof.
 intros Z0 B L U G.
 pose proof (scale_square z Z0) as SQ.
 assert (A:4*(mdeZ (Z.of_nat z)+1)+12*Z.of_nat z+64<=p4 z) by (unfold mdeZ;nia).
 unfold vendV,phase4. cbv zeta.
 assert (H:lval [0%nat] z J=J+2) by (unfold lval;rewrite B;change (hv [0%nat]) with 0;lia).
 rewrite H. replace (Z.of_N (N.of_nat g)) with (Z.of_nat g) by lia.
 repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end. reflexivity.
Qed.
Theorem behind5 q p I g : scales5 q p -> within5 q I -> p4 (p+q)<=Z.of_nat g ->
 StepOKC (awake q p I) (fbehindV p g) (length (fbVL p g))
    (out5 (p+q) (trainValue4 q p I) g).
Proof.
 intros H M G.
 destruct (wake5_guards _ _ _ H M) as (_ & _ & _ & _ & _ & _ & Gate & _).
 pose proof (train5 q p _ (proj1 H) (proj2 H) Gate) as T.
 pose proof (vtrainC_ok _ _ _ T) as R. rewrite dts_dtsN in R.
 destruct (train5_bounds _ _ _ H M) as (B & A & U).
 assert (K:(10<=p+q)%nat) by (destruct H as ((P & _) & _);lia).
 pose proof (vendVC_ok _ _ _ (end5_guard _ _ g K B A U G)) as D. rewrite Nat2N.id in D.
 rewrite fbVL_len. exact (StepOKC_trans _ _ _ _ _ _ _ R D).
Qed.
End lin3e249_end.

Module lin3e249_pass.
Import lin3r_rules lin3k_phi lin3b1_jump lin3e107_cfold lin3e240_count lin3e213_contact lin3e240_finish lin3e249_guard lin3e133_foldv lin3e133_vlife
 lin3e249_count lin3e249_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition through5 q p I g := out5 (p+q) (trainValue4 q p I) g.
Definition word5 p g := 8*Lp p+4*p+14+g.
Theorem frozenV_sweep q p I g :
 scales5 q p -> within5 q I -> (p4 (p+q)<=Z.of_nat g)%Z ->
 StepOKC (waking q I) (fun r=>lin3e52_even.fzV (S p) ([S0]^^(NV p+g) *> r))
    (word5 p g) (through5 q p I g).
Proof.
 intros H M D W G R l n r.
 destruct (wake5_guards _ _ _ H M) as (P & Q & A & B & C & E & _).
 destruct (fzV_fzW p P) as (Y & EY & EF). rewrite EF.
 destruct (counted_V q p Y I g EY P Q A B C E W G R l n r)
   as (X & T & u & J & F & L).
 rewrite (fzWL_len p Y P EY g) in L.
 destruct (behind5 q p I g H M D X T J l u r) as (Z & V & m & U & K & Z0).
 exists Z,V,m. split;[exact U|]. split;[exact (evstep_trans _ _ _ _ F K)|].
 unfold word5,through5. lia.
Qed.
Definition left5 q p D B g l r dst :=
 let s:=through5 q p (value q D) g in
 exists Y V m, Rep s Y V /\
 m+clS s Y+N.to_nat V=B+word5 p g /\
 dst=cfgS s Y l m ([S0]^^(N.to_nat V) *> r).
Theorem pass5 q p D B g l r :
 scales5 q p -> (p4 (p+q)<=Z.of_nat g)%Z -> within5 q (value q D) ->
 ready q D B ->
 exists dst, point q D B l (lin3e52_even.fzV (S p) ([S0]^^(NV p+g) *> r)) -[tm]->* dst /\
 left5 q p D B g l r dst.
Proof.
 intros H G M (J & Z0 & C).
 assert (Q:10<=q) by (destruct H as ((P & K) & _);lia).
 destruct (expose q _ _ _ ltac:(lia) J) as (W & R & E & Eq).
 destruct (frozenV_sweep q p _ g H M G _ _ R l (counter q D B) r) as (Y & V & m & T & Run & L).
 rewrite Nat2N.id in Run,L.
 unfold point. rewrite Eq. eexists. split;[exact Run|].
 exists Y,V,m. split;[exact T|]. split;[|reflexivity].
 change (clS (waking q (value q D)) W=cellsFN (evenF q) (atJ q D)) in E.
 unfold lin3e190_merge.mass in C. lia.
Qed.
End lin3e249_pass.

Module lin3e249_room.
Import lin3e82_word lin3e213_train lin3e213_contact lin3e249_end lin3m2_ahalf lin3e190_merge lin3e38_lvk lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition blank5 z := Z.to_nat (p4 z).
Definition extra5 z := 64*blank5 z.
Definition final5 z := 2+z.
Definition net5 z J := (endV5 z J-65*p4 z)%Z.
Lemma blank5_eq z : Z.of_nat (blank5 z)=p4 z.
Proof. unfold blank5. pose proof (four_pos z). lia. Qed.
Lemma room5 z J W G v :
 let f:=final5 z in let V:=net5 z J in let g:=N.to_nat G+extra5 z in
 10<=z -> (p4 z<=32*J /\ 2*J<=7*p4 z)%Z ->
 Rep (out5 z J (blank5 z)) W G ->
 data KE [] f V (full KE [] W v g) W v g /\
 (V+Z.of_nat (cOv f)<=base f)%Z.
Proof.
 intros f V g K (L & U) (X & A & _ & E).
 change (length W=f) in A.
 change (Eh [] W=(endV5 z J-Z.of_nat (blank5 z)+Z.of_N G)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 pose proof (lin3e38_lvk.p4_lin z ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (blank5_eq z). pose proof (base_range f) as C. pose proof (proj1 (cOv_spec f)) as O.
 assert (F:f=2+z) by reflexivity.
 unfold net5 in V. unfold endV5 in V,E. unfold extra5 in g.
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact A|].
   split;[unfold room,g;lia|]. split;[unfold g,V;lia|reflexivity].
 - unfold V. lia.
Qed.
End lin3e249_room.

Module lin3e249_fall.
Import lin3r_rules lin3r_round lin3t_round lin3b2_rle lin3e9_inv lin3e107_cfold lin3e213_contact lin3e240_finish lin3e249_guard lin3e249_range
 lin3e249_end lin3m2_ahalf lin3e249_pass lin3e190_merge lin3e234_fall lin3e249_room lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition overflow5 l f a := ls l (btoks []) {{C}}> [S1] *> [S0]^^(N.to_nat a) *> WOv f *> 0inf.
Definition token5 q p D B :=
 let z:=p+q in let J:=trainValue4 q p (value q D) in
 (5+Z.of_nat (B+word5 p 0)+endV5 z J+lin3e190_merge.bias [] (final5 z) tE)%Z.
Lemma down5 q p D B l c :
 let z:=p+q in let I:=value q D in
 scales5 q p -> within5 q I ->
 left5 q p D B (blank5 z) l 0inf c ->
 exists a, (2<=a)%N /\ Z.of_N a=token5 q p D B /\
 c -[tm]->+ overflow5 l (final5 z) a.
Proof.
 intros z I H M (W & G & v & R & A & ->).
 destruct (train5_bounds _ _ _ H M) as (_ & L & U).
 assert (K:10<=z) by (destruct H as ((P & _) & _);unfold z;lia).
 set (J:=trainValue4 q p I) in *.
 destruct (room5 z J W G v K (conj L U) R) as (C & E).
 destruct (discard KE [] _ _ _ W v _ l 0inf ltac:(discriminate) C)
  as (s & m & h & _ & O & Y & T & Run).
 destruct (even_fall _ _ _ _ _ _ O Y T E) as (X & F & V).
 eexists. split;[exact F|]. split.
 - rewrite X. change (v+cl KE [] W+N.to_nat G=B+word5 p (blank5 z)) in A.
   unfold token5. fold z I J. pose proof (blank5_eq z).
   unfold full,net5,extra5,word5 in *. lia.
 - specialize (V l [] 0inf). unfold overflow3 in V. rewrite zeros_inf in V.
   unfold packet in Run. rewrite zeros_inf in Run. rewrite zeros_inf.
   exact (evstep_progress_trans _ _ _ _ Run V).
Qed.
Theorem overflowV q p D B l :
 scales5 q p -> within5 q (value q D) -> ready q D B ->
 exists a, (2<=a)%N /\ Z.of_N a=token5 q p D B /\
 point q D B l (lin3e52_even.fzV (S p) 0inf) -[tm]->+ overflow5 l (final5 (p+q)) a.
Proof.
 intros H M R.
 destruct (pass5 q p D B (blank5 (p+q)) l 0inf H ltac:(rewrite blank5_eq;lia) M R)
  as (c & T & A).
 rewrite zeros_inf in T.
 destruct (down5 q p D B l c H M A) as (a & F & E & V).
 exists a. exact (conj F (conj E (evstep_progress_trans _ _ _ _ T V))).
Qed.
End lin3e249_fall.
