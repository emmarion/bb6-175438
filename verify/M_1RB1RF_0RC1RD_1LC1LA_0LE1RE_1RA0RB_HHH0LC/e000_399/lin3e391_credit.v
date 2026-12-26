From L3 Require lin3e20_zone lin3e212_merge lin3e214_ceiling lin3e216_room lin3e221_loop lin3e251_deposit lin3e252_class lin3e262_seed lin3e306_contact lin3e306_cross lin3e306_gap lin3e368_opening lin3e371_end lin3e372_price lin3e380_budget lin3e384_deficit lin3e385_gap lin3e386_fund lin3e38_sz lin3e39_sz lin3e40_w4 lin3e41_tow lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_sz lin3e39_sz lin3e40_w4 lin3e41_tow lin3e42_fast lin3e221_loop lin3e251_deposit lin3e252_class lin3e262_seed lin3e306_gap lin3e306_contact lin3e372_price lin3e371_end lin3e368_opening lin3e380_budget lin3e384_deficit lin3e385_gap lin3e386_fund lin3e214_ceiling lin3e212_merge lin3e216_room lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi.
Lemma mass_at_hit d v h :
 let P:=dP d in let q:=PEof P in
 RegA P -> LvD d -> lin3e306_cross.admissible_input d v ->
 p4 q<=2*deficit P v h -> Z.of_nat (contact_mass P v h)<=256*p4 q.
Proof.
 intros P q A L V Low. destruct (input_range _ _ L V) as [R U]. fold P in U.
 pose proof (proj1 A) as H.
 pose proof (lin3e214_ceiling.ceiling P A v ltac:(pose proof (proj1 H);lia) U) as D.
 change (2*lin3e212_merge.debit P v<3*4^Z.of_nat q) in D.
 rewrite <-p4_eq in D. unfold deficit in Low.
 pose proof (L_A P H). pose proof (n_A P H). pose proof (A_big P H).
 pose proof (OGPE_R P H).
 pose proof (compare_p4 P q ltac:(unfold q,PEof;lia)) as B. rewrite (p4_eq P) in B.
 unfold contact_mass. rewrite Z2Nat.id by lia. lia.
Qed.
Theorem token_cap n v h :
 let ka:=level n in let P:=front4 ka in let q:=highQ n in let p:=exitHeight n in
 branch n=false -> allows4 ka v -> hitData ka v h ->
 endToken q p (deficit P v h) (contact_mass P v h)<=16*p4 (returnSize n).
Proof.
 intros ka P q p Br Ok [[Low _] _]. fold P in Low.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (high_scale n Br) as [A B]. fold p q in A,B.
 pose proof (regular_below n Br) as C. fold ka P p in C.
 assert (Eq:q=(2*P+4)%nat) by reflexivity.
 apply end_limit;[exact A|lia|exact Low|].
 exact (mass_at_hit (highD ka) v h (regA_PL ka 3 K) (lvg4_K ka K) Ok Low).
Qed.
