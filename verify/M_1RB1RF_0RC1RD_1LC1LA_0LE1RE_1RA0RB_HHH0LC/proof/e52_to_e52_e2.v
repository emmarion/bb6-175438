(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e131_to_f79_base d18_to_d26_hand b2_to_s3_walk e136_to_e608_balance e93_to_e191_boundary r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e136_fs.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e93_sweep lin3e107_cfold lin3e136_gap lin3e136_frz lin3d25_train lin3b2_rle.
(* Every register that ends before the next word. Without a head digit it freezes,
   with one it dies and puts two counts on the stack. In both cases it takes endNeed
   blanks, and the counter gets everything spent so far plus endGap. Both depend on
   the register alone. *)
Definition endOK (st:sst) : Prop :=
 match st with
 | (_,[],q,V) => 2<=q /\ (12*Z.of_nat q<=V)%Z
 | (_,[h],q,V) => 2<=q /\ (12*Z.of_nat q<=V+Z.of_nat h*p4 (S q))%Z
 | _ => False
 end.
Definition endGap (st:sst) : Z :=
 match st with
 | (k,[],q,V) => freeze_count k (V-4*Z.of_nat q)
 | (k,_,q,V) => V+p4 (S q)-4*Z.of_nat q+tofs k-2
 end%Z.
Definition endNeed (st:sst) : Z :=
 match st with
 | (_,[],q,V) => V+2*Z.of_nat q+4+cwx q
 | (_,_,q,V) => V+p4 (S q)+8*Z.of_nat (Lp (q-1))+8
 end%Z.
Definition endCfg l K g (st:sst) r :=
 match st with
 | (k,[],q,_) => lin3t_round.CHr l K (repeat Tp (S g)) (freeze_tape k q r)
 | (k,_,q,_) => lin3t_round.CHr l (2::3+g::K) (repeat Tp (S (6*Lp (q-1)))) (train (endBy k) (q-1) 0 r)
 end.
Theorem gap_end st W G g : endOK st -> Rep st W G -> (endNeed st<=Z.of_nat g)%Z -> forall l K n r, exists y,
 cfgS st W (ls l K) n ([S0]^^(N.to_nat G) *> [S0]^^g *> r) -[tm]->+ endCfg l K y st ([S0]^^(Z.to_nat (Z.of_nat g-endNeed st)) *> r) /\
 Z.of_nat (S y)=(Z.of_nat (n+clS st W+N.to_nat G)+endGap st)%Z.
Proof.
 destruct st as [[[k Hd] q] V]. intros E (A & L & H & U) Need l K n r.
 assert (R:Rep (k,Hd,q,(V-Z.of_nat g)%Z) W (G+N.of_nat g)) by (split;[exact A|split;[exact L|split;[exact H|lia]]]).
 rewrite <-zeros_add. replace (N.to_nat G+g) with (N.to_nat (G+N.of_nat g)) by lia. cbn [clS cfgS].
 destruct Hd as [|h [|h2 hs]];[| |contradiction];destruct E as (Q & Low);cbn [endNeed endGap endCfg] in *.
 - assert (Eg:gfrz q (V-Z.of_nat g)=(Z.of_nat g-(V+2*Z.of_nat q+4+cwx q))%Z) by (unfold gfrz;lia).
   destruct (freeze k q _ W _ ltac:(destruct (isV k);lia) R ltac:(lia) ltac:(lia) l K n r) as (Y & T & Eq). rewrite Eg in T.
   destruct Y as [|y];[destruct k;cbn [tofs] in Eq;lia|]. exists y. split;[exact T|].
   destruct k;cbn [freeze_count isV kT tlen tc length tofs] in *;lia.
 - assert (Eg:gdead q (V-Z.of_nat g)=(Z.of_nat g-(V+p4 (S q)+8*Z.of_nat (Lp (q-1))+8))%Z) by (unfold gdead;lia).
   destruct (death k h q _ W _ Q R ltac:(lia) ltac:(lia) (ls l K) n r) as (Y & T & Eq). rewrite Eg in T.
   assert (Y3:3<=Y).
   { apply Nat.leb_le in H. pose proof (Z.mul_le_mono_nonneg_r (Z.of_nat h) 1 (p4 (S q)) ltac:(pose proof (four_pos (S q));lia) ltac:(lia)).
     clear - Eq Low Q H0;destruct k;cbn [tofs] in Eq;lia. }
   replace Y with (3+(Y-3)) in T by lia. exists (Y-3). split;[|lia].
   unfold lin3t_round.CHr. rewrite lin3w_episodes.rs_rep_nil. exact T.
Qed.
(* A continuation of blanks has every gap that is needed. *)
Corollary blank_end s obj len st : lin3f79_base.StepOKL s obj len st -> endOK st ->
 forall W G, Rep s W G -> forall l K n, exists g,
 cfgS s W (ls l K) n ([S0]^^(N.to_nat G) *> obj 0inf) -[tm]->+ endCfg l K g st 0inf /\
 Z.of_nat (S g)=(Z.of_nat (n+clS s W+N.to_nat G+len)+endGap st)%Z.
Proof.
 intros H E W G R l K n. destruct (lin3f79_base.step_run _ _ _ _ _ _ H R (ls l K) n 0inf) as (X & D & j & A & Run & C).
 destruct (gap_end st X D (Z.to_nat (endNeed st)) E A ltac:(lia) l K j 0inf) as (g & T & Eq). rewrite zeros_inf in Run. rewrite !zeros_inf in T.
 exists g. split;[exact (evstep_progress_trans _ _ _ _ Run T)|lia].
Qed.
End lin3e136_fs.
