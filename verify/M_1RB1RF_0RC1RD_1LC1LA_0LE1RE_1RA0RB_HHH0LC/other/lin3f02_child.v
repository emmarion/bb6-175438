From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e137_cnt lin3e326_suffix.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv lin3e94_trunc.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c1_entry lin3d18_frame lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_ind lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res lin3e21_res lin3e70_step lin3e96_ind lin3e101_hand lin3e82_word lin3b1_jump lin3s7_blk lin3e112_cls lin3e112_join lin3e122_seq lin3e477_count lin3e331_read lin3e705_end lin3e706_join lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma left_one m : leftCount m=1 <-> (m mod 4=0 \/ m mod 4=1).
Proof.
 unfold leftCount. rewrite (pair_selected m false). unfold lin3e137_cnt.hf.
 assert (X:exists x,m=2*x \/ m=2*x+1).
 { exists (m/2). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. }
 assert (Y:exists y,(m+1)/2=2*y \/ (m+1)/2=2*y+1).
 { exists ((m+1)/2/2). pose proof (Nat.div_mod_eq ((m+1)/2) 2).
   pose proof (Nat.mod_upper_bound ((m+1)/2) 2 ltac:(lia)). lia. }
 pose proof (Nat.div_mod_eq (m+1) 2) as D2. pose proof (Nat.mod_upper_bound (m+1) 2 ltac:(lia)) as B2.
 pose proof (Nat.div_mod_eq m 4) as D4. pose proof (Nat.mod_upper_bound m 4 ltac:(lia)) as B4.
 set (hm:=(m+1)/2) in *. set (r2:=(m+1) mod 2) in *. set (j4:=m/4) in *. set (r4:=m mod 4) in *.
 destruct X as (x & [X|X]),Y as (y & [Y|Y]);rewrite Y.
 - assert (A:Nat.even m=true) by (apply Nat.even_spec;exists x;lia).
   assert (B:Nat.odd (2*y)=false) by (rewrite Nat.odd_mul;reflexivity).
   rewrite A,B. cbn [Bool.eqb]. lia.
 - assert (A:Nat.even m=true) by (apply Nat.even_spec;exists x;lia).
   assert (B:Nat.odd (2*y+1)=true) by (apply Nat.odd_spec;exists y;lia).
   rewrite A,B. cbn [Bool.eqb]. lia.
 - assert (A:Nat.even m=false).
   { assert (Z:Nat.odd m=true) by (apply Nat.odd_spec;exists x;lia).
     unfold Nat.odd in Z. destruct (Nat.even m);[discriminate|reflexivity]. }
   assert (B:Nat.odd (2*y)=false) by (rewrite Nat.odd_mul;reflexivity).
   rewrite A,B. cbn [Bool.eqb negb]. lia.
 - assert (A:Nat.even m=false).
   { assert (Z:Nat.odd m=true) by (apply Nat.odd_spec;exists x;lia).
     unfold Nat.odd in Z. destruct (Nat.even m);[discriminate|reflexivity]. }
   assert (B:Nat.odd (2*y+1)=true) by (apply Nat.odd_spec;exists y;lia).
   rewrite A,B. cbn [Bool.eqb negb]. lia.
Qed.
Definition overParent m (s:sst) W (K:list nat) np G n (obj:side->side) :=
 cfgS s W (ls (Lpin m) (K++[O;np])) n ([S0]^^(N.to_nat G) *> obj 0inf).
Definition atChild m Fb t g R dst :=
 let q:=qE m in
 exists s' np,1<=s'<=2*Lp q /\ UO q t1 s'=LamL m Fb /\ NF (blkS q s') /\
 (Z.of_nat np=tAzE (seqL m)-3*Z.of_nat s')%Z /\
 Rep (scE m Fb) (WcE m) (N.of_nat (GE m Fb)) /\
 dst=overParent m (scE m Fb) (WcE m) (Kpar q s') np (N.of_nat (GE m Fb)) 2 (incoming m t g R).
Theorem singleton_child m Fb n Gx R cf :
 Nat.even m=false -> 1<=n -> expOK (i0K (S m+2)+(nnL m-2)) (n+1) ->
 TrS (S m+2) (nnL m) n Gx [] R (lin3e326_suffix.last_left (S m+2) (nnL m) (Lres m Fb)) cf ->
 exists dst,cf -[tm]->+ dst /\ atChild m Fb n Gx R dst.
Proof.
 intros Em N1 E H.
 assert (J:nnL m=nnE m) by (unfold nnL;rewrite Em;reflexivity).
 assert (H':TrS (S m+2) (nnE m) n Gx [] R
   (resN (LE (seqL m) (FbStop m Fb))
     [(nk (P0K (S m+2)) (dK (S m+2)) (G0K (S m+2)) (nnE m),Wk (P0K (S m+2)) (dK (S m+2)) (G0K (S m+2)) (nnE m))]) cf).
 { rewrite <-J. revert H. unfold lin3e326_suffix.last_left,Lres. rewrite Em. exact (fun x=>x). }
 destruct (EB_join m Fb n Gx [] R cf Em N1 H' (eb4 m Fb Em)) as (s' & np & B1 & B2 & B4 & B5 & RR).
 rewrite J in E. rewrite (lead_ok (S m+2) (nnE m) n Gx R ltac:(lia) E) in RR.
 assert (H5:(5<=LpN (qE m-1))%N)
   by (rewrite LpN_eq;pose proof (lin3c1_entry.Lp_ge5 (qE m-1) ltac:(lia));lia).
 assert (HL:length (WcE m)=qE m-1) by apply blkN_length.
 assert (HRp:Rep (scE m Fb) (WcE m) (N.of_nat (GE m Fb))).
 { unfold Rep. split;[intro E0;rewrite E0 in HL;cbn [length] in HL;lia|]. split;[exact HL|].
   split;[reflexivity|]. unfold Eh. cbn [hv]. lia. }
 eexists. split;[exact RR|].
 exists s',np. split;[exact B1|]. split;[exact B2|]. split;[exact B4|]. split;[exact B5|].
 split;[exact HRp|].
 unfold overParent,incoming. rewrite J. cbn [cfgS].
 rewrite (endO0 (WcE m) (qE m-1) _ _ _ HL H5 eq_refl),Nat2N.id. reflexivity.
Qed.
