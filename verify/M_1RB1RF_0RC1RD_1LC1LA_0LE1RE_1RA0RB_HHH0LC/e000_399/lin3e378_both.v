From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e25_body lin3r_rules lin3e372_entry lin3e368_opening lin3e374_dates lin3e236_fresh lin3e375_size lin3e377_exit lin3e377_date lin3e377_bridge lin3e377_prices lin3e377_step lin3e377_law.
Import ListNotations.
From L3 Require Import lin3e378_bounds lin3e378_launch lin3e378_refusal.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition atRefusal n l r v b src :=
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 8 0 in let i:=indexB irr 8 0 in let t:=waitB irr 8 0 in
 exists R rs z c,
 src -[tm]->+ c /\ atTwo n l r v b c /\ launch n l R rs z v c /\
 mk6 *> rearOut irr (shape n) b r=den R 0inf /\
 boundary n irr k i t l R 15 [freshL rs z;freshL [] v] c.
Theorem opening_refusal n l r y f src :
 1<=n -> initialTests n -> Fin r -> oneClock n l r y f src ->
 let '(v,b):=restartMap n y f in atRefusal n l r v b src.
Proof.
 intros N Test F (Price & g & Rt & -> & Paid & Tail & Schedule & Tower).
 destruct (read_single n l Rt y src _ Schedule Tower) as (rs & Len & Row).
 assert (One:entryOne n l y g r src).
 { split;[exact Price|]. split;[exact Paid|]. exists Rt,rs. exact (conj Len (conj Tail Row)). }
 pose proof (seven_shifts n l y g r src N Test One) as Cost.
 pose proof (third_guards n N Test) as (_ & J & _ & W).
 pose proof (funded_launch _ _ _ _ _ _ F (through_contact _ _ _ _ _ _ Test F One)) as Path.
 destruct (restartMap n y (farArg (branch n) (middleSize n) g)) as [v b].
 destruct Path as (R & xs & z & c & P & Start & Two & Rear).
 exists R,xs,z,c. split;[exact P|]. split;[exact Two|]. split;[exact Start|].
 split;[exact Rear|]. destruct Start as (Size & A).
 set (irr:=branch n) in *.
 exact (proj2 (depth_refusal 7 3 n irr (pairsB irr 8 0) (indexB irr 8 0) (waitB irr 8 0)
    l R xs z (seedBalance n) 7 1 (freshL [] v) c ltac:(lia) ltac:(change (15<16);lia)
    (proj2 Test) W ltac:(rewrite Size;lia) J Cost (le_n 7) eq_refl A)).
Qed.
