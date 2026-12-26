From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_episodes.
From L3 Require Import lin3e83_law lin3e26_step lin3e30_gen.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e19_cert lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3e9_inv lin3e137_emp lin3e16_turn lin3e94_trunc lin3e33_trunc lin3e94_reg lin3e452_exit lin3e452_debt lin3e451_pairs.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section EndPair.
Variable ka : nat.
Hypothesis K : (3<=ka)%nat.
Notation P0 := (P0K ka).
Notation kc := (lin3e36_res.kcK ka).
Notation c1 := (c1Z P0 (dK ka) kc).
Notation kp := (kpZ P0 kc).
Notation atR a := (Z.of_nat (rk P0 (dK ka) (G0K ka) a)).
Definition remaining_side i t Gx R :=
 trailR (map (fun r => (fB P0 r - 2)%N) (rzT ka i t))
    ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den R 0inf).
Definition OneLeft a t Gx R l dst :=
 let i:=(i0K ka+(a-2))%nat in
 exists X g,(2<=X)%N /\ 30*(Z.of_N X-6)=L30 P0 c1 kp kc (atR a) /\
 3*Z.of_nat g=14-tokJ ka (i+2) 2 /\
 dst=plain_return ka l X g (remaining_side i t Gx R).
Theorem zero_pair nn a t Gx R l c :
 fitsK ka nn -> (4<=a)%nat -> (a+1<=nn)%nat ->
 let i:=(i0K ka+(a-2))%nat in
 expOK i 2 -> tokJ ka (i+2) 2<=14 ->
 TrS ka a t Gx [] R (residual ka a 2 l) c ->
 exists dst,c -[tm]->+ dst /\ OneLeft a t Gx R l dst.
Proof.
 intros F A B i E T Start.
 destruct (trs_chr_any ka a t Gx [] R _ c K Start) as (X0 & top & r0 & H & L & Eq & U & Y).
 fold i in Y. change (rs (tl0 (lin3w_episodes.fw top [Tp])) r0=
     [S0]^^(N.to_nat (X0-2)) *> remaining_side i t Gx R) in Y.
 pose proof (ResOK_K ka nn K F 1 a A ltac:(lia)) as Res.
 pose proof Res as (_ & _ & _ & _ & Prev & _).
 assert (Head:30*remT ka i 2=R30 P0 c1 kp kc (debc P0) (atR (a-4)%nat)).
 { unfold TrS,InvS in Start. destruct Start as (_ & _ & _ & N & _ & HD & _).
   unfold rzT in *. destruct t;[contradiction|]. exact HD. }
 destruct (short_bill ka K i _ _ E Prev Head T) as (g & D & G).
 assert (Split:residual ka a 2 l=resS26 l (chks P0 (dK ka) (G0K ka) a 1)).
 { pose proof (pair_suffix ka l 1 a 0 K) as Q. exact Q. }
 rewrite Split in Eq. cbn [chks resS26 chk6] in Eq,Res.
 destruct (direct_place ka K _ _ _ _ _ _ _ _ l _ _ X0 top r0 _ g Res H L D U Y)
    as (X & J & LL & Run).
 rewrite Eq. eexists. split;[exact Run|].
 exists X,g. exact (conj J (conj LL (conj G eq_refl))).
Qed.
End EndPair.
