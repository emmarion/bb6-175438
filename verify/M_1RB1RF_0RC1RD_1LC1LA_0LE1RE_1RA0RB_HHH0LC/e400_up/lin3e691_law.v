From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e214_end lin3e221_loop lin3e306_descend lin3e306_gap lin3e371_end lin3e476_step lin3e546_gate lin3e584_plan lin3e606_gate lin3e687_row lin3e691_drive lin3e691_plan lin3e91_chain lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e221_loop lin3e476_step lin3e584_plan lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
From L3 Require Import lin3e371_end lin3e546_gate lin3e606_gate lin3e687_row lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootLimit lin3e602_seed.measuredSeed LevelInv.
From L3 Require Import lin3e91_chain lin3e691_drive lin3e691_plan lin3e214_end lin3e306_gap lin3e306_descend lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque dbAt.
Definition driven n bare u gd rho z dst :=
 let k:=level n in let Q:=driveDate z in
 rootLimit k Q /\ exists f, f<=gd /\ f mod 4=rho /\
 atDrive n (Fb1R (S n)) Q (altitude k z) (dbAt k z) bare u f dst.
Theorem to_drive n bare u gd rho src z :
 let k:=level n in
 LevelInv n bare u gd rho src -> z+6<=k -> altitude k z+3<=reserve_at bare u ->
 exists dst,src -[tm]->+ dst /\ driven n bare u gd rho z dst.
Proof.
 intros k A L H.
 destruct (before_drive _ _ _ _ _ _ z A L H) as (B & f & s & w & t & D & R & Path & M & V).
 destruct (run_drive _ _ _ _ _ _ _ _ _ _ _ H M V) as (dst & Run & End).
 exists dst. split;[exact (progress_trans _ _ _ _ Path Run)|].
 split;[exact B|]. exists f. exact (conj D (conj R End)).
Qed.
Lemma drive_digit C x v p f :
 bres (endValue (PEof C) p (deficit C x (left_gap C v))-Z.of_nat f)=f mod 4.
Proof.
 unfold bres,endValue,dvValue. apply Nat2Z.inj. rewrite Nat2Z.inj_mod.
 rewrite Z2Nat.id by (apply Z.mod_pos_bound;lia). lia.
Qed.
